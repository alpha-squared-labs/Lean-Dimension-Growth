/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionArithmeticTower
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionAdic
import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.TensorProduct.Finite

/-! The finite stable levels give a finitely generated integral compact group
for every flat arithmetic lattice over a finite field, in every degree. -/
public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.LAdicTower Opposite
open AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
private theorem divideFiniteTowers {R : Type} [CommRing R]
    (D : ℕᵒᵖ ⥤ ModuleCat.{1} R) [∀ i, Finite (D.obj i)] (m : ℕ) (x : ↑(limit D))
    (div : ∀ i, ∃ y : D.obj i, m • y = limit.π D i x) : ∃ y : ↑(limit D), m • y = x := by
  let T : ℕᵒᵖ ⥤ Type 1 := {
    obj i := {y : D.obj i // m • y = limit.π D i x}
    map := fun {i j} f ↦ ↾fun y ↦ ⟨D.map f y.val, by
      rw [← map_nsmul, y.property]
      exact ConcreteCategory.congr_hom (limit.w D f) x⟩
    map_id := fun i ↦ by ext y; exact ConcreteCategory.congr_hom (D.map_id i) y.val
    map_comp := fun f g ↦ by ext y; exact ConcreteCategory.congr_hom (D.map_comp f g) y.val }
  have : ∀ i, Finite (T.obj i) := fun i ↦ inferInstanceAs (Finite {y : D.obj i // _})
  have : ∀ i, Nonempty (T.obj i) := fun i ↦ ⟨⟨(div i).choose, (div i).choose_spec⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system T
  let y : (D ⋙ forget _).sections := ⟨fun i ↦ (s i).val, fun f ↦ congrArg Subtype.val (hs f)⟩
  let c := isLimitOfPreserves (forget (ModuleCat R)) (limit.isLimit D)
  refine ⟨(Types.isLimitEquivSections c).symm y, Concrete.limit_ext D _ _ fun i ↦ ?_⟩
  rw [map_nsmul]
  exact (congrArg (m • ·) (Types.isLimitEquivSections_symm_apply c y i)).trans (s i).property

private theorem finiteOfFirstReduction (ℓ : ℕ) [Fact ℓ.Prime]
    (D : ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[ℓ])
    (ann : ∀ i (x : D.obj i), ℓ ^ (i.unop+1) • x = 0)
    [Finite (D.obj (op 0))]
    (divide : ∀ x : ↑(limit D), limit.π D (op 0) x = 0 → ∃ y : ↑(limit D), ℓ • y = x) :
    Module.Finite ℤ_[ℓ] ↑(limit D) := by
  let I : Ideal ℤ_[ℓ] := Ideal.span {(ℓ : ℤ_[ℓ])}
  have : IsPrecomplete I ℤ_[ℓ] := by
    change IsPrecomplete (Ideal.span {(ℓ : ℤ_[ℓ])}) ℤ_[ℓ]
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  have : IsHausdorff I ↑(limit D) := by
    constructor
    intro x hx
    apply Concrete.limit_ext D
    intro i
    have mem := SModEq.zero.mp (hx (i.unop+1))
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at mem
    obtain ⟨y, _, hy⟩ := mem
    rw [← hy, map_smul, map_zero]
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using ann i (limit.π D i y)
  let f := (limit.π D (op 0)).hom
  have ker : (I • ⊤ : Submodule ℤ_[ℓ] ↑(limit D)) = LinearMap.ker f := by
    ext x
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, _, rfl⟩
      rw [map_smul, Nat.cast_smul_eq_nsmul]
      simpa using ann (op 0) (f y)
    · intro hx
      obtain ⟨y, hy⟩ := divide x hx
      exact ⟨y, Submodule.mem_top, (Nat.cast_smul_eq_nsmul ℤ_[ℓ] ℓ y).trans hy⟩
  have : Finite (↑(limit D) ⧸ (I • ⊤ : Submodule ℤ_[ℓ] ↑(limit D))) := by
    rw [ker]
    exact Finite.of_injective _ (Subtype.val_injective.comp f.quotKerEquivRange.injective)
  exact Module.Finite.of_finite_quotient_smul_top I _


/-- Finite levels of a strict binary tower give a finitely generated inverse limit. -/
theorem strictLimitFinite (P : ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2]) (h : IsStrict P 2) [∀ i, Finite (P.obj i)] :
    Module.Finite ℤ_[2] ↑(limit P) := by
  apply finiteOfFirstReduction 2 P (fun i x ↦ ConcreteCategory.congr_hom (h.annihilated i.unop) x)
  intro x hx
  apply divideFiniteTowers P 2 x
  intro i
  let u := towerMap P (Nat.zero_le i.unop)
  have z : (2 • 𝟙 (P.obj i)) ≫ u = 0 := by
    change (2^(0+1) • 𝟙 _) ≫ u = 0
    rw [CategoryTheory.Preadditive.nsmul_comp,Category.id_comp,← Category.comp_id u,
      ← CategoryTheory.Preadditive.comp_nsmul,h.annihilated 0,comp_zero]
  let C := ShortComplex.mk _ _ z
  have ex : C.Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    exact fun _ v hv ↦ h.towerMap_exact (Nat.zero_le i.unop) v hv
  apply ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp ex _).mp
  exact (ConcreteCategory.congr_hom (limit.w P (homOfLE (Nat.zero_le i.unop)).op) x).trans hx

variable (B : BigEtaleSite.{0}) (X : B.Scheme)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2 ^ (n + 1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (2 ^ (n + 1))))]
  [IsNoetherian X.obj]
  {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (F : LAdicSheaf.{0,1} B X 2)
local notation "K" => AlgebraicClosure k
local notation "T" => LAdicSheaf.padicTower B X 2 F
local notation "D" => arithmeticCompactDerived ℤ_[2] f j K
local notation "aRow" q:arg => LAdicSheaf.geometricCompactlySupportedCohomologySystem B X 2 f j K F q


theorem arithmeticRestrictionRationalFinite (flat : ∀ n, PowExact 2 (n+1) (LAdicSheaf.etaleLevel B X 2 F n)) (q : ℤ) :
    Module.Finite ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j K F q) := by
  let W := restrictionCohomologyTower B X f j F
  let H := arithmeticRestrictionTowerLES B X f j F flat q
  have wf (a i) : Finite ((W a).obj i) := arithmeticRestrictionTowerFinite B X f j F a i
  have : IsNoetherianObject (towerObj (W (q+1)) 0) := compactRestrictionNoetherian _
  let P := H.stableImageTower
  have (i : ℕᵒᵖ) : Finite (P.obj i) := Finite.of_injective (H.stableImageι.app (op i.unop))
    ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have h := arithmeticRestrictionTowerAnn B X f j F q
  have hp : IsStrict P 2 := IsStrict.of_isCokernel (H.stableImage_annihilated h) (H.stableImageTransition_isCokernel h)
  have := strictLimitFinite P hp
  have : IsIso (limMap H.stableImageι) := isIso_limMap_of_proInverse H.stableImageι (fun n ↦ n + H.shift + 1)
    (fun n ↦ by omega) (fun _ _ h ↦ by dsimp; omega) H.stableImageRetraction
    (fun _ _ h ↦ H.towerMap_stableImageRetraction h) H.stableImageRetraction_ι H.stableImageι_stableImageRetraction
  let iso := asIso (limMap H.stableImageι) ≪≫ HasLimit.isoOfNatIso (arithmeticRestrictionTowerIso B X f j F q)
  have : Module.Finite ℤ_[2] ↑(limit (aRow q)) := Module.Finite.equiv iso.toLinearEquiv
  exact inferInstanceAs (Module.Finite ℚ_[2] (TensorProduct ℤ_[2] ℚ_[2] ↑(limit (aRow q))))

end DimensionGrowth.BettiPhaseGraph
