/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveProjectionFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The difference between the original coordinate sum and that on a
suitable plane image is bounded independently of the residue field. -/
public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

omit [Fintype k] in
private theorem fibre_complexity (S : Set (Vec (Alg k) (n+1))) {b : ℕ} (cx : complexity S b) (y : Alg k) :
    complexity {x | x∈S ∧ x (Fin.last n)=y} (b+(n+1+1+1)+b*(n+1+1+1)) := by
  let v : Vec (Alg k) (n+1+1) := Fin.append (Pi.single (Fin.last n) 1) (fun _ : Fin 1 ↦ y)
  have eq : topTwistHyperplaneCut S v={x | x∈S ∧ x (Fin.last n)=y} := by
    ext x
    have hd : front v=Pi.single (Fin.last n) 1 := funext (Fin.append_left _ _)
    have last : v (Fin.last (n+1))=y := Fin.append_right _ _ 0
    simp [topTwistHyperplaneCut,hd,last,dot,Pi.single_apply]
  rw [←eq]
  exact topTwist_cutComplexity S cx v

/-- For bounded geometric fibres the plane projection preserves the
character sum up to a uniform additive error in the original field. -/
theorem curveProjection_sum_error (S : Set (Vec (Alg k) (n+1)))
    (stable : topTwistGroundMask S) (finite : ∀ y : Alg k,{x | x∈S ∧ x (Fin.last n)=y}.Finite)
    (M : ℕ) (size : ∀ y : k,({x | x∈S ∧ x (Fin.last n)=algebraMap k (Alg k) y} : Set _).ncard≤M) :
    ∃ t : k,∀ ψ : AddChar k ℂ,
      ‖topTwistMaskedSum S (X (Fin.last n)) ψ-
       topTwistMaskedSum (curvePlaneProjection (algebraMap k (Alg k) t) '' S) (X (Fin.last 1)) ψ‖≤
        ((n+1)*M^2*(2*M):ℕ) := by
  classical
  let ι := algebraMap k (Alg k)
  let F (y : k) := (finite (ι y)).toFinset
  have mem (y : k) (x) : x∈F y ↔ x∈S ∧ x (Fin.last n)=ι y := (finite _).mem_toFinset
  have bound (y) : (F y).card≤M := by simpa only [Set.ncard_eq_toFinset_card _ (finite _)] using size y
  obtain ⟨t,selected⟩ := curveProjection_exists_separating F M bound
  let J := curvePlaneProjection (n:=n) (ι t)
  let G (y : k) := (F y).image J
  have member (y : k) (x) : x∈G y ↔ x∈J '' S ∧ x (Fin.last 1)=ι y := by
    constructor
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact ⟨Set.mem_image_of_mem _ ((mem y z).mp hz).1,((mem y z).mp hz).2⟩
    · rintro ⟨⟨z,hz,rfl⟩,eq⟩
      exact mem_image.mpr ⟨z,(mem y z).mpr ⟨hz,eq⟩,rfl⟩
  let bad := univ.filter fun y : k ↦ ¬Set.InjOn (curveProjectionValue (ι t)) (F y : Set (Vec (Alg k) (n+1)))
  have eq (y : k) (good : y∉bad) : (curveRationalFibre (F y)).card=(curveRationalFibre (G y)).card := by
    apply curveProjection_rationalCard
    · intro σ x hx
      obtain ⟨sx,level⟩ := (mem y x).mp hx
      exact (mem ..).mpr ⟨(stable σ x).mpr sx,show σ (x (Fin.last n))=ι y by rw [level,σ.commutes]⟩
    by_contra ne
    exact good (mem_filter.mpr ⟨mem_univ _,ne⟩)
  refine ⟨t,fun ψ ↦ ?_⟩
  rw [curveMaskedSum_by_level S F mem,curveMaskedSum_by_level (J '' S) G member,←sum_sub_distrib]
  let A (y : k) := ((curveRationalFibre (F y)).card : ℂ)*ψ y-((curveRationalFibre (G y)).card : ℂ)*ψ y
  change ‖∑ y,A y‖≤_
  rw [←sum_subset (subset_univ bad) (fun y _ hy ↦ by simp [A,eq y hy])]
  have small (y) : ‖A y‖≤(2*M:ℕ) := by
    have b₁ := (curveRationalFibre_card (F y)).trans (bound y)
    have b₂ := (curveRationalFibre_card (G y)).trans (card_image_le.trans (bound y))
    have mag : ‖ψ y‖=1 := ψ.norm_apply y
    calc
      _ ≤ _ := norm_sub_le ..
      _ = ((curveRationalFibre (F y)).card : ℝ)+(curveRationalFibre (G y)).card := by
        simp [mag]
      _ ≤ _ := by exact_mod_cast (show (curveRationalFibre (F y)).card+(curveRationalFibre (G y)).card≤2*M by omega)
  calc
    _ ≤ ∑ y∈bad,‖A y‖ := norm_sum_le ..
    _ ≤ ∑ _∈bad,((2*M:ℕ):ℝ) := sum_le_sum (fun y _ ↦ small y)
    _ = (bad.card : ℝ)*(2*M:ℕ) := by simp
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right (2*M) selected

/-- Uniformity of the comparison before choosing the curve and the field. -/
theorem curveProjection_uniform_error (n b : ℕ) :
    ∃ D : ℕ,∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) (n+1))),
      complexity S b → topTwistGroundMask S → (∀ y : Alg k,{x | x∈S ∧ x (Fin.last n)=y}.Finite) →
      ∃ t : k,∀ ψ : AddChar k ℂ,
        ‖topTwistMaskedSum S (X (Fin.last n)) ψ-
          topTwistMaskedSum (curvePlaneProjection (algebraMap k (Alg k) t) '' S) (X (Fin.last 1)) ψ‖≤D := by
  obtain ⟨C,_,count⟩ := finiteConstructible_card (b+(n+1+1+1)+b*(n+1+1+1)) (n+1)
  let M := ⌈C⌉₊
  refine ⟨(n+1)*M^2*(2*M),fun k _ _ S cx stab finite ↦ ?_⟩
  apply curveProjection_sum_error S stab finite M
  intro y
  exact Nat.cast_le.mp (((count (Alg k) _ (fibre_complexity S cx _) (finite _)).2).trans (Nat.le_ceil C))

end DimensionGrowth
