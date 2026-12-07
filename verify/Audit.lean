import NexusPit

/-!
NX-096 — Bağımlılık kapanışı denetimi (salt okuma).
Çalıştırma (proje kökünde): `lake env lean verify/NX096/Audit.lean`

Her hedef teorem için:
* ispat kapanışı: tip + değer üzerinden geçişli olarak kullanılan bütün sabitler
  (tümevarımlı tiplerin yapıcıları ve özyineleyicileri dahil);
* kapanıştaki aksiyomlar, `sorryAx`, `ofReduceBool`/`ofReduceNat`/`trustCompiler`,
  `unsafe`/`partial`/`opaque` sabitler, `implemented_by`/`extern` öznitelikleri;
* ifade kapanışı: TEOREMLERİN ispatına girmeden yalnız tip + tanım gövdeleri üzerinden
  kapanış. İfadenin anlamı bu kümeye bağlıdır; içindeki proje sabitleri ve örnekler
  (instance) elle denetlenmelidir.
-/

open Lean Meta Elab Command

namespace NX096

/-- Bir sabitin doğrudan kullandığı sabitler. `followProofs = false` iken teorem ispatlarına
girilmez (ifade kapanışı). -/
def directDeps (ci : ConstantInfo) (followProofs : Bool) : List Name :=
  let fromType := ci.type.getUsedConstants.toList
  let fromVal : List Name :=
    match ci with
    | .thmInfo v => if followProofs then v.value.getUsedConstants.toList else []
    | .defnInfo v => v.value.getUsedConstants.toList
    | .opaqueInfo v => v.value.getUsedConstants.toList
    | _ => []
  let extra : List Name :=
    match ci with
    | .inductInfo v => v.ctors ++ [v.name ++ `rec] ++ v.all
    | .ctorInfo v => [v.induct]
    | .recInfo v => v.all ++ (v.rules.map (·.ctor))
    | _ => []
  fromType ++ fromVal ++ extra

partial def closureAux (env : Environment) (followProofs : Bool) :
    List Name → NameSet → NameSet
  | [], s => s
  | n :: rest, s =>
    if s.contains n then closureAux env followProofs rest s
    else
      let s := s.insert n
      match env.find? n with
      | none => closureAux env followProofs rest s
      | some ci => closureAux env followProofs (directDeps ci followProofs ++ rest) s

def closure (env : Environment) (roots : List Name) (followProofs : Bool) : NameSet :=
  closureAux env followProofs roots {}

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `«(bu dosya)»

def pkgOf (m : Name) : String :=
  match m.components.head? with
  | some r => r.toString
  | none => "?"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo v =>
    match v.safety with
    | .unsafe => "def(unsafe)"
    | .partial => "def(partial)"
    | .safe => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo v => if v.isUnsafe then "opaque(unsafe)" else "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo v => if v.isUnsafe then "inductive(unsafe)" else "inductive"
  | .ctorInfo v => if v.isUnsafe then "ctor(unsafe)" else "ctor"
  | .recInfo v => if v.isUnsafe then "rec(unsafe)" else "rec"

def suspicious : List Name :=
  [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler,
   `Lean.reduceBool, `Lean.reduceNat]

def report (target : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains target do
    logInfo m!"HEDEF BULUNAMADI: {target}"
    return
  let cl := closure env [target] true
  let names := cl.toList
  let mut byPkg : Std.HashMap String Nat := {}
  let mut axioms : Array Name := #[]
  let mut bad : Array String := #[]
  let mut proj : Array String := #[]
  for n in names do
    let m := moduleOf env n
    byPkg := byPkg.insert (pkgOf m) (byPkg.getD (pkgOf m) 0 + 1)
    match env.find? n with
    | none => bad := bad.push s!"ORTAMDA YOK: {n}"
    | some ci =>
      let k := kindOf ci
      if k == "axiom" then axioms := axioms.push n
      if k.endsWith "(unsafe)" || k == "def(partial)" || k.startsWith "opaque" then
        bad := bad.push s!"{k}: {n} [{m}]"
      if suspicious.contains n then bad := bad.push s!"ŞÜPHELİ SABİT: {n}"
      if (Compiler.implementedByAttr.getParam? env n).isSome then
        bad := bad.push s!"implemented_by: {n} [{m}]"
      if isExtern env n then
        bad := bad.push s!"extern: {n} [{m}]"
      if pkgOf m == "NexusPit" then proj := proj.push s!"{k} {n} [{m}]"
  let pkgs := byPkg.toList.map (fun (p, c) => s!"{p}={c}")
  -- ifade kapanışı
  let st := closure env [target] false
  let mut stProj : Array String := #[]
  let mut stInst : Array String := #[]
  for n in st.toList do
    let m := moduleOf env n
    if pkgOf m == "NexusPit" then
      if let some ci := env.find? n then
        stProj := stProj.push s!"{kindOf ci} {n}"
        if (← liftCoreM (Meta.isInstance n)) then stInst := stInst.push n.toString
  let opaques := bad.filter (fun s => s.startsWith "opaque")
  let realBad := bad.filter (fun s => !(s.startsWith "opaque" || s.startsWith "implemented_by"
    || s.startsWith "extern" || s.startsWith "def(unsafe)" || s.startsWith "def(partial)"))
  logInfo m!"=== {target}
ispat kapanışı: {names.length} sabit; paketlere göre: {pkgs}
aksiyomlar: {axioms.toList}
proje sabitleri (ispat kapanışında): {proj.size}
çekirdek açısından kırmızı bayrak (sorryAx/ofReduce*/trustCompiler/eksik sabit): {realBad.toList}
opaque/unsafe/partial/implemented_by/extern: {bad.size}
  proje modüllerinden olanlar: {(bad.filter (fun s => (s.splitOn "[NexusPit").length > 1)).toList}
  opaque olanlar: {opaques.toList}
  tam liste: {(bad.qsort (· < ·)).toList}
ifade kapanışı: {st.toList.length} sabit; proje sabitleri: {stProj.size}; proje örnekleri: {stInst.toList}"

def reportStatementProj (target : Name) : CommandElabM Unit := do
  let env ← getEnv
  let st := closure env [target] false
  let mut out : Array String := #[]
  for n in st.toList do
    let m := moduleOf env n
    if pkgOf m == "NexusPit" then
      if let some ci := env.find? n then out := out.push s!"  {kindOf ci} {n} [{m}]"
  let sorted := out.qsort (· < ·)
  logInfo m!"=== {target} — İFADE KAPANIŞINDAKİ PROJE SABİTLERİ ({sorted.size}):\n{String.intercalate "\n" sorted.toList}"

def reportProofProj (target : Name) : CommandElabM Unit := do
  let env ← getEnv
  let cl := closure env [target] true
  let mut out : Array String := #[]
  for n in cl.toList do
    let m := moduleOf env n
    if pkgOf m == "NexusPit" then
      if let some ci := env.find? n then out := out.push s!"  {kindOf ci} {n} [{m}]"
  let sorted := out.qsort (· < ·)
  logInfo m!"=== {target} — İSPAT KAPANIŞINDAKİ PROJE SABİTLERİ ({sorted.size}):\n{String.intercalate "\n" sorted.toList}"

/-- Projede tanımlanan bütün sabitler arasında aksiyom / unsafe / partial / opaque /
implemented_by / extern taraması. -/
def scanProject : CommandElabM Unit := do
  let env ← getEnv
  let mut total : Nat := 0
  let mut flagged : Array String := #[]
  let mut axs : Array Name := #[]
  let all : Array (Name × ConstantInfo) :=
    env.constants.fold (fun acc n ci => acc.push (n, ci)) #[]
  for (n, ci) in all do
    let m := moduleOf env n
    if pkgOf m == "NexusPit" then
      total := total + 1
      let k := kindOf ci
      if k == "axiom" then axs := axs.push n
      if k.endsWith "(unsafe)" || k == "def(partial)" || k.startsWith "opaque" then
        flagged := flagged.push s!"{k}: {n} [{m}]"
      if (Compiler.implementedByAttr.getParam? env n).isSome then
        flagged := flagged.push s!"implemented_by: {n} [{m}]"
      if isExtern env n then flagged := flagged.push s!"extern: {n} [{m}]"
  logInfo m!"=== PROJE TARAMASI: NexusPit modüllerinde {total} sabit
proje aksiyomları: {axs.toList}
unsafe/partial/opaque/implemented_by/extern: {flagged.toList}"

end NX096

open NX096 in
run_cmd do
  scanProject
  for t in [``NexusPit.Formula.representation_hardness_set,
            ``NexusPit.Formula.representation_hardness_read5,
            ``NexusPit.Formula.pitOrig_correct,
            ``NexusPit.Formula.pitStd_correct,
            ``NexusPit.Formula.readK_iff_kStd,
            ``NexusPit.Formula.bStd_le',
            ``NexusPit.Formula.satNK_eq,
            ``NexusPit.Formula.pitK_correct,
            ``NexusPit.Formula.pitK_poly,
            ``NexusPit.Formula.length_pts_le,
            ``NexusPit.Formula.lt_neff_iff] do
    report t
  reportStatementProj ``NexusPit.Formula.representation_hardness_set
  reportStatementProj ``NexusPit.Formula.pitOrig_correct
  reportStatementProj ``NexusPit.Formula.pitK_correct
  reportStatementProj ``NexusPit.Formula.pitStd_correct
  reportStatementProj ``NexusPit.Formula.readK_iff_kStd
  reportProofProj ``NexusPit.Formula.representation_hardness_set
