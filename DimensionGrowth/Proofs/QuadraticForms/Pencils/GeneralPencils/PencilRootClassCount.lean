/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootSplitImages
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPolarImages

/-! Actual differences for the last flag of the regular quotient count in eight effective variables. Taking
representatives first modulo C ∩ ker(a) and then modulo C separates
the two polar ranks. Each summation uses its own lattice of short
differences. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- A uniform bound for singleton classes when the dimension of the
original rational radical may vary with the equation. -/
theorem pencilRoot_singletons (K : Type) [Field K] [NumberField K] (n : ℕ) (D η : ℝ)
    (one : 1≤D) (pos : 0<η) : ∃ I>(0:ℝ), ∀ (E : Submodule K (Vec K n)) (B : ℝ) (X : Set (Vec K n)),
      1≤B → 2≤finrank K E → planeHeight E≤D*B^(finrank K E-2) →
      X⊆integralBox K n B → X.InjOn E.mkQ → CardBound X (I*B^((n:ℝ)-2+η)) := by
  choose c cp counts using fun i : Fin (n+1) ↦ smallRadical_quotientClasses K n i.val
  let J := 1+∑ i,c i
  have jp : 0<J := lt_add_of_pos_of_le one_pos (Finset.sum_nonneg fun i _ ↦ (cp i).le)
  refine ⟨J*D,mul_pos jp (zero_lt_one.trans_le one),?_⟩
  intro E B X bo rank ht within inj
  have rn := E.finrank_le.trans_eq (finrank_fin_fun K)
  let i : Fin (n+1) := ⟨n-finrank K E,by omega⟩
  have size : finrank K E+i.val=n := by dsimp only [i]; omega
  have count := counts i E B size bo
  have maps : Set.MapsTo E.mkQ X (E.mkQ '' integralBox K n B) := fun _ hx ↦ Set.mem_image_of_mem _ (within hx)
  refine ⟨Set.Finite.of_injOn maps inj count.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj count.1)).trans (count.2.trans ?_)⟩
  have cJ : c i≤J := (Finset.single_le_sum (fun j _ ↦ (cp j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  have bp := zero_lt_one.trans_le bo
  have epos : 0≤planeHeight E := (Height.mulHeight_pos _).le
  calc
    _ ≤ J*(D*B^(finrank K E-2))*B^i.val := by gcongr
    _ = J*D*B^(finrank K E-2+i.val) := by rw [pow_add]; ring
    _ ≤ _ := by
      rw [←Real.rpow_natCast]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg jp.le (zero_le_one.trans one))
      apply Real.rpow_le_rpow_of_exponent_le bo
      have dims : finrank K E-2+i.val+2=n := by omega
      have realDims : ((finrank K E-2+i.val:ℕ):ℝ)+2=n := by exact_mod_cast dims
      linarith

/-- An injective subset of a quotient contains no two distinct points
whose difference belongs to its defining subspace. -/
private theorem diff_outside_of_injective {K : Type} [Field K] {n : ℕ} {X : Set (Vec K n)}
    {V : Submodule K (Vec K n)} (inj : X.InjOn V.mkQ) {x y : Vec K n} (hx : x∈X) (hy : y∈X)
    (neq : x≠y) : x-y∉V := by
  intro hv
  apply neq
  apply inj hx hy
  apply sub_eq_zero.mp
  rw [←map_sub]
  exact (Submodule.Quotient.mk_eq_zero V).mpr hv

/-- On any set of original points injective modulo the common radical,
both possible polar types reach the dimension-growth exponent. -/
theorem pencilRoot_injectiveClassCount (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0<n) (D η : ℝ) (one : 1≤D) (pos : 0<η) :
    ∃ c>(0:ℝ), ∀ (F : Poly K n) (S : Submodule K (Vec K n)) (P : PencilRootCoordinates S)
      (B : ℝ) (X : Set (Vec K n)), F.IsHomogeneous 3 → 2≤B → shortFree F B → coeffHeight F≤D*B^D →
      (∀ x∈S, eval x F=0) →
      (∀ W : Submodule K (Vec K n), n≤finrank K W+2 → (∀ x∈W, eval x F=0) → W=S) →
      let E := P.secondRadical F
      2≤finrank K E → planeHeight E≤D*B^(finrank K E-2) →
      X⊆zeroBox F B → X.InjOn (pencilTangentRadical F S).mkQ → CardBound X (c*B^((n:ℝ)-2+η)) := by
  obtain ⟨I,hI,single⟩ := pencilRoot_singletons K n D η one pos
  obtain ⟨u,hu,irreducible⟩ := smallRadical_integralPolarImage K n η pos
  obtain ⟨v,hv,split⟩ := pencilRoot_splitImage lattice flag K n hn D η one pos
  obtain ⟨s,hs,outer⟩ := shortPolarClassDifferences_of_injectiveSubsets lattice K n I u η hI hu
  obtain ⟨c,hc,inner⟩ := shortPolarClassDifferences_of_injectiveSubsets lattice K n s v η hs hv
  refine ⟨c,hc,?_⟩
  intro F S P B X hom big free coeff van unique E rank ht box inj
  let V := E ⊓ (P.squareCoefficient F).ker
  let A := pencilTangentRadical F S
  have bo : 1≤B := by linarith
  have sing : (E : Set _)⊆singularCone F := P.secondRadical_singular hom van
  have distinct {x y : Vec K n} (nv : x-y∉vertex F) : x≠y := fun eq ↦ nv (by simp [eq,vertex])
  apply inner F V V B X (fun h ↦ h∉A ∧ h∉vertex F) hom bo free
    (fun _ hx ↦ sing hx.1) le_rfl box
  · intro T within vary
    apply outer F E E B T (fun h ↦ h∉A ∧ P.squareCoefficient F h≠0) hom bo free sing le_rfl (within.trans box)
    · intro Y sub injY
      exact single E B Y bo rank ht (fun _ hx ↦ (box (within (sub hx))).1) injY
    · intro x hx y hy same nv
      have neq := distinct nv
      exact ⟨same,diff_outside_of_injective inj (within hx) (within hy) neq,
        fun z ↦ diff_outside_of_injective vary hx hy neq (show x-y∈V from ⟨same,z⟩)⟩
    · intro h he _ kept
      have eff := P.rootPolar_rankThree hom van he.1 kept.1 kept.2
      rw [←cubicHessianMap_apply hom] at eff
      change (quadricHessian K n (polar F h)).rank=3 at eff
      rw [quadricHessian_rank_effective (cubicPolar_homogeneous hom h)] at eff
      exact irreducible F E _ B T h hom sing (integralBoxSpan_le ..) he
        (quadratic_geoForm_of_threeEffective (cubicPolar_homogeneous hom h) eff.ge)
        big (fun _ hx ↦ (box (within hx)).1)
  · intro x hx y hy same nv
    exact ⟨same,diff_outside_of_injective inj hx hy (distinct nv),nv⟩
  · intro h hh short kept
    exact (split F S P B h hom big coeff van unique hh kept.1 kept.2 short).subset
      (Set.image_mono fun _ hx ↦ ⟨box hx.1,hx.2⟩)

end DimensionGrowth
