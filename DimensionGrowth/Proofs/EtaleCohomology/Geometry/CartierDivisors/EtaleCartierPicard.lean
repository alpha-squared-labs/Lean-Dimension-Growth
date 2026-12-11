/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleKummerDegreeTrace
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleArithmeticPullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! The divisorial description of the étale Picard group. On every étale
test object over an integral scheme the regular units inject into the
units of its generic fibre. The sheaf quotient therefore gives the
Cartier divisor sequence directly on the site used by the Kummer class.
The quotient of its global sections by principal divisors identifies
with the kernel of restriction in degree one. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
local notation "Ab" => AddCommGrpCat.{0}
set_option quotPrecheck false in
local notation "H" A:arg i:arg => Sheaf.H.{0} A i

abbrev regularUnitMap {A B : Scheme.{0}} (g : A ⟶ B) :
    AddCommGrpCat.of (Additive Γ(B, ⊤)ˣ) ⟶ AddCommGrpCat.of (Additive Γ(A, ⊤)ˣ) :=
  AddCommGrpCat.ofHom (Units.map g.appTop.hom.toMonoidHom).toAdditive

theorem regularUnitMap_comp {A B Z : Scheme.{0}} (g : A ⟶ B) (h : B ⟶ Z) :
    regularUnitMap (g ≫ h) = regularUnitMap h ≫ regularUnitMap g := by
  apply AddCommGrpCat.hom_ext
  ext x
  change Additive Γ(Z,⊤)ˣ at x
  apply Units.ext
  exact congr($(Scheme.Hom.comp_appTop g h) x.toMul.val)

/-- On an étale test object U this is pullback of units from U to U ×_Y X. -/
def etaleUnitsRestriction :
    etaleUnits Y ⟶ ((etaleBaseChange f).sheafPushforwardContinuous Ab
      Y.smallEtaleTopology X.smallEtaleTopology).obj (etaleUnits X) where
  hom :=
    { app U := regularUnitMap (pullback.fst U.unop.hom f)
      naturality := by
        intro U V a
        have comm : ((etaleBaseChange f).map a.unop).left ≫ pullback.fst U.unop.hom f =
            pullback.fst V.unop.hom f ≫ a.unop.left := pullback.lift_fst ..
        exact (regularUnitMap_comp _ _).symm.trans ((congrArg regularUnitMap comm.symm).trans (regularUnitMap_comp _ _)) }

/-- Schematic density remains true after every étale base change. -/
instance etaleUnitsRestriction_mono [QuasiCompact f] [IsSchemeTheoreticallyDominant f] :
    Mono (etaleUnitsRestriction f) := by
  have monoApp (U : Y.Etaleᵒᵖ) : Mono ((etaleUnitsRestriction f).hom.app U) := by
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    intro x y h
    change Additive Γ(U.unop.left,⊤)ˣ at x y
    apply Units.ext
    exact (pullback.fst U.unop.hom f).app_injective ⊤ (congrArg Units.val h)
  have : Mono (etaleUnitsRestriction f).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf Y.smallEtaleTopology Ab).mono_of_mono_map this

variable (C : Scheme.{0}) [IsIntegral C]

abbrev genericInclusion := C.fromSpecStalk (genericPoint C)

private instance genericQuasiCompact : QuasiCompact (genericInclusion C) :=
  have : Finite (Spec C.functionField) := inferInstanceAs (Finite (PrimeSpectrum C.functionField))
  ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩

private instance genericSchematicDominance : IsSchemeTheoreticallyDominant (genericInclusion C) :=
  IsSchemeTheoreticallyDominant.of_isDominant _

/-- Regular units, generic units and Cartier divisors on the original small étale site. -/
abbrev etaleCartierSequence := ShortComplex.cokernelSequence (etaleUnitsRestriction (genericInclusion C))

theorem etaleCartierSequence_shortExact : (etaleCartierSequence C).ShortExact :=
  TauCeti.cokernelSequence_shortExact _

local notation "D" => etaleCartierSequence C
local notation "short" => etaleCartierSequence_shortExact C

/-- The domain of the principal divisor map consists of rational
functions on C which are nonzero at its generic point. -/
def globalGenericUnits : H (D).X₂ 0 ≃+ Additive C.functionFieldˣ := by
  let T : IsTerminal (baseObject C) :=
    IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ h ↦ eq_toBase h)
  let i := genericInclusion C
  let snd := pullback.snd (𝟙 C) i
  have : IsIso snd := inferInstanceAs (IsIso (pullback.snd (𝟙 C) i))
  let e := (asIso snd.appTop).symm ≪≫ Scheme.ΓSpecIso C.functionField
  exact (Sheaf.H.equiv₀ (D).X₂ T).trans
    (Units.mapEquiv e.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

/-- The principal divisor homomorphism on K(C)ˣ. -/
def principalEtaleCartierDivisor : Additive C.functionFieldˣ →+ H (D).X₃ 0 :=
  (Sheaf.H.map (D).g 0).comp (globalGenericUnits C).symm.toAddMonoidHom

theorem principalEtaleCartierDivisor_range :
    (principalEtaleCartierDivisor C).range = (Sheaf.H.map (D).g 0).range := by
  ext d
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(globalGenericUnits C).symm a,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨globalGenericUnits C x, by simp [principalEtaleCartierDivisor]⟩

/-- Cartier divisors modulo principal divisors map isomorphically onto
the classes of the actual small étale H¹(G_m) killed in H¹(η_* G_m). -/
def etaleCartierClassEquiv :
    (H (D).X₃ 0 ⧸ (principalEtaleCartierDivisor C).range) ≃+ (Sheaf.H.map (D).f 1).ker := by
  let δ := Sheaf.H.δ short 0 1 rfl
  have principal : (Sheaf.H.map (D).g 0).range = δ.ker := by
    ext d
    exact (Sheaf.H.exact_map_δ short 0 1 rfl d).symm
  have generic : δ.range = (Sheaf.H.map (D).f 1).ker := by
    ext x
    exact (Sheaf.H.exact_δ_map short 0 1 rfl x).symm
  exact (QuotientAddGroup.quotientAddEquivOfEq ((principalEtaleCartierDivisor_range C).trans principal)).trans
    ((QuotientAddGroup.quotientKerEquivRange δ).trans (AddEquiv.addSubgroupCongr generic))


local notation "u" => etaleBaseChange f
local notation "pf" => (u).sheafPushforwardContinuous Ab Y.smallEtaleTopology X.smallEtaleTopology

/-- Inverse image on small étale abelian sheaves preserves finite limits. -/
theorem pullbackAbelianFiniteLimits : PreservesFiniteLimits (arithmeticPullback f Ab) where
  preservesFiniteLimits _ _ _ := ⟨fun {_} ↦ { preserves {_} hc := ⟨by
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms Ab).jointlyReflectsLimit
    intro q
    apply Classical.choice
    rcases q with ⟨_,⟨x⟩⟩
    let z := geometricPoint x
    exact ⟨IsLimit.mapConeEquiv (arithmeticPullbackStalk f Ab z).symm
      (isLimitOfPreserves (Scheme.pointSmallEtale (z ≫ f)).sheafFiber hc)⟩⟩ }⟩

private def baseTerminal (S : Scheme.{0}) : IsTerminal (baseObject S) :=
  IsTerminal.ofUniqueHom (fun U ↦ toBase U) (fun _ h ↦ eq_toBase h)

private def pushGlobalEquiv (F : Sheaf X.smallEtaleTopology Ab) :
    H ((pf).obj F) 0 ≃+ H F 0 :=
  (Sheaf.H.equiv₀ _ (baseTerminal Y)).trans
    (Sheaf.H.equiv₀ F ((baseTerminal Y).isTerminalObj (u) _)).symm

private theorem pushGlobalEquiv_natural {F G : Sheaf X.smallEtaleTopology Ab} (φ : F ⟶ G)
    (x : H ((pf).obj F) 0) :
    pushGlobalEquiv f G (Sheaf.H.map ((pf).map φ) 0 x) =
      Sheaf.H.map φ 0 (pushGlobalEquiv f F x) := by
  let t := (baseTerminal Y).isTerminalObj (u) _
  let tY := baseTerminal Y
  let x₀ := Sheaf.H.equiv₀ ((pf).obj F) tY x
  change (Sheaf.H.equiv₀ G t).symm (Sheaf.H.equiv₀ ((pf).obj G) tY
      (Sheaf.H.map ((pf).map φ) 0 x)) = Sheaf.H.map φ 0 ((Sheaf.H.equiv₀ F t).symm x₀)
  exact (congrArg (Sheaf.H.equiv₀ G t).symm
    (Sheaf.H.equiv₀_naturality tY ((pf).map φ) x).symm).trans
      (Sheaf.H.equiv₀_symm_naturality t φ x₀).symm

/-- The degree-one Leray injection in its vanishing form: ordinary H¹ of
a direct image vanishes as soon as H¹ on the source vanishes. -/
theorem pushforward_H1_vanishes (F : Sheaf X.smallEtaleTopology Ab) (van : Subsingleton (H F 1)) :
    Subsingleton (H ((pf).obj F) 1) := by
  let adj := (u).sheafAdjunctionContinuous Ab Y.smallEtaleTopology X.smallEtaleTopology
  have := pullbackAbelianFiniteLimits f
  have : PreservesLimitsOfSize.{0,0} (pf) := adj.rightAdjoint_preservesLimits
  have : (pf).Additive := (pf).additive_of_preserves_binary_products
  let S := ShortComplex.cokernelSequence (Injective.ι F)
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact (Injective.ι F)
  have : Mono S.f := hS.mono_f
  have hT := TauCeti.cokernelSequence_shortExact ((pf).map S.f)
  have : Mono ((pf).cokernelMapFToMapX₃ S) := ((pf).shortExact_cokernelMapFToMapX₃ hS).mono_f
  have : Injective ((pf).obj S.X₂) := adj.map_injective _ (inferInstanceAs (Injective (Injective.under F)))
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨v,rfl⟩ := Sheaf.H.δ_surjective hT 0 1 rfl (inferInstanceAs (Subsingleton (H ((pf).obj S.X₂) 1))) x
  let z := Sheaf.H.map ((pf).cokernelMapFToMapX₃ S) 0 v
  obtain ⟨w,hw⟩ := (Sheaf.H.exact_map_δ hS 0 1 rfl (pushGlobalEquiv f _ z)).1 (van.elim _ _)
  let y := (pushGlobalEquiv f _).symm w
  have hy : Sheaf.H.map ((pf).map S.g) 0 y = z := by
    apply (pushGlobalEquiv f _).injective
    rw [pushGlobalEquiv_natural, AddEquiv.apply_symm_apply, hw]
  have hv : Sheaf.H.map (cokernel.π ((pf).map S.f)) 0 y = v := by
    apply Sheaf.H.map_injective ((pf).cokernelMapFToMapX₃ S)
    rw [← Sheaf.H.map_comp_apply, Functor.π_cokernelMapFToMapX₃]
    exact hy
  exact (Sheaf.H.exact_map_δ hT 0 1 rfl v).mpr ⟨y,hv⟩

/-- Field Hilbert 90 on the small étale site suffices for the full
Cartier divisor description of the étale Picard cohomology of C. -/
def etalePicardOfGenericHilbert90 (van : Subsingleton (H (etaleUnits (Spec C.functionField)) 1)) :
    (H (D).X₃ 0 ⧸ (principalEtaleCartierDivisor C).range) ≃+ H (etaleUnits C) 1 := by
  have zero : Subsingleton (H (D).X₂ 1) :=
    pushforward_H1_vanishes (genericInclusion C) (etaleUnits (Spec C.functionField)) van
  have allClasses : (Sheaf.H.map (D).f 1).ker = ⊤ :=
    top_unique (fun x _ ↦ zero.elim _ _)
  exact (etaleCartierClassEquiv C).trans
    ((AddEquiv.addSubgroupCongr allClasses).trans AddSubgroup.topEquiv)

/-- A Cartier divisor maps to the connecting class of its local generic
equations. This fixes the normalization of the comparison. -/
theorem etalePicardOfGenericHilbert90_mk (van : Subsingleton (H (etaleUnits (Spec C.functionField)) 1))
    (d : H (D).X₃ 0) :
    etalePicardOfGenericHilbert90 C van (QuotientAddGroup.mk d) = Sheaf.H.δ short 0 1 rfl d := rfl

/-- The Kummer class of a divisor D vanishes exactly when D differs from
an n-fold divisor by the divisor of a rational function. The criterion
only uses the generic field calculation for H¹, in every invertible
positive exponent. -/
theorem etaleCartierKummer_zero_iff (van : Subsingleton (H (etaleUnits (Spec C.functionField)) 1))
    (n : ℕ) (pos : 0 < n) (unit : IsUnit (n : Γ(C,⊤))) (d : H (D).X₃ 0) :
    Sheaf.H.δ (smallKummer_shortExact C n pos unit) 1 2 rfl (Sheaf.H.δ short 0 1 rfl d) = 0 ↔
      ∃ (e : H (D).X₃ 0) (a : Additive C.functionFieldˣ), d = n • e + principalEtaleCartierDivisor C a := by
  let cl := Sheaf.H.δ short 0 1 rfl
  have kerPrincipal (z : H (D).X₃ 0) : cl z = 0 ↔ z ∈ (principalEtaleCartierDivisor C).range := by
    rw [principalEtaleCartierDivisor_range]
    exact Sheaf.H.exact_map_δ short 0 1 rfl z
  rw [smallKummer_boundary_zero_iff C n pos unit]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨q,rfl⟩ := (etalePicardOfGenericHilbert90 C van).surjective w
    obtain ⟨e,rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    change n • cl e = cl d at hw
    obtain ⟨a, ha⟩ := (kerPrincipal (d - n • e)).mp (by rw [map_sub,map_nsmul,hw,sub_self])
    exact ⟨e,a,by rw [ha,add_comm,sub_add_cancel]⟩
  · rintro ⟨e,a,rfl⟩
    refine ⟨cl e,?_⟩
    change n • cl e = cl (n • e + principalEtaleCartierDivisor C a)
    rw [map_add, map_nsmul, (kerPrincipal _).mpr ⟨a,rfl⟩, add_zero]

variable (van : Subsingleton (H (etaleUnits (Spec C.functionField)) 1))
  (deg : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0 →+ ℤ) (principal : ∀ a, deg (principalEtaleCartierDivisor C a) = 0)

/-- Descent of a divisor degree along the Cartier comparison. -/
def etaleCartierPicardDegree : H (etaleUnits C) 1 →+ ℤ :=
  (QuotientAddGroup.lift _ deg (by rintro _ ⟨a,rfl⟩; exact principal a)).comp
    (etalePicardOfGenericHilbert90 C van).symm.toAddMonoidHom

@[simp] theorem etaleCartierPicardDegree_class (d : H (D).X₃ 0) :
    etaleCartierPicardDegree C van deg principal (Sheaf.H.δ short 0 1 rfl d) = deg d := by
  rw [← etalePicardOfGenericHilbert90_mk C van d]
  change (QuotientAddGroup.lift _ deg (by rintro _ ⟨a,rfl⟩; exact principal a)) ((etalePicardOfGenericHilbert90 C van).symm
    (etalePicardOfGenericHilbert90 C van (QuotientAddGroup.mk d))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

/-- Equality up to a principal divisor of the degree-zero divisors with
doubles is sufficient for two-divisibility on the cohomological Picard group. -/
theorem etaleCartierPicardDegree_divide
    (parity : ∀ d, deg d = 0 → ∃ (e : H (D).X₃ 0) (a : Additive C.functionFieldˣ),
      d = 2 • e + principalEtaleCartierDivisor C a) :
    ∀ z, etaleCartierPicardDegree C van deg principal z = 0 →
      ∃ w, 2 • w = z := by
  intro z hz
  obtain ⟨q,rfl⟩ := (etalePicardOfGenericHilbert90 C van).surjective z
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  rw [show etalePicardOfGenericHilbert90 C van ((QuotientAddGroup.mk' _) d) =
      Sheaf.H.δ short 0 1 rfl d from etalePicardOfGenericHilbert90_mk C van d] at hz ⊢
  obtain ⟨e,a,ha⟩ := parity d ((etaleCartierPicardDegree_class C van deg principal d).symm.trans hz)
  have kill : Sheaf.H.δ short 0 1 rfl (principalEtaleCartierDivisor C a) = 0 :=
    (Sheaf.H.exact_map_δ short 0 1 rfl _).mpr ⟨(globalGenericUnits C).symm a,rfl⟩
  exact ⟨Sheaf.H.δ short 0 1 rfl e, by rw [ha, map_add, map_nsmul, kill, add_zero]⟩

end DimensionGrowth.EtaleCompactSections
