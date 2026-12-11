/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Linear sections avoiding a cone. The dimension count takes place
over the original infinite field and works for unions of exceptional
loci. It does not require irreducibility or reducedness. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {n : ℕ}

omit [Infinite k] in
/-- Translating a set by a vector subspace adds at most its vector
dimension to the dimension of the closure. -/
theorem subspaceSum_dimension (S : Set (Vec k n)) (U : Submodule k (Vec k n)) :
    affineDim {z | ∃ x ∈ S, ∃ w ∈ U, z = x+w} ≤ affineDim S + finrank k U := by
  let r := finrank k U
  let B := finBasis k U
  let P (i : Fin n) : Poly k (n+r) := X (i.castAdd r) +
    ∑ j : Fin r, C ((B j).val i) * X (j.natAdd n)
  apply (affineDim_mono (T:=parametrizedImage S P) ?_).trans (parametrizedImage_dimension S P)
  rintro _ ⟨x,hx,w,hw,rfl⟩
  let v : U := ⟨w,hw⟩
  refine ⟨x,hx,B.repr v,?_⟩
  funext i
  have coeff := congrArg (fun z : U ↦ z.val i) (B.sum_repr v)
  simp only [P,map_add,map_sum,map_mul,eval_C,eval_X,Fin.append_left,Fin.append_right,Pi.add_apply]
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at coeff
  exact congrArg (x i + ·) ((Finset.sum_congr rfl fun j _ ↦ mul_comm ..).trans coeff)

/-- An r-dimensional vector space can avoid all nonzero points of a
cone of affine dimension at most n-r. At each step a direction is
chosen outside the sum of the cone and the previously chosen space. -/
theorem cone_avoidingSubspace {S : Set (Vec k n)} {b r : ℕ}
    (origin : 0 ∈ S) (scale : ∀ c : k, ∀ x ∈ S, c • x ∈ S)
    (dim : dimAtMost S b) (room : b+r ≤ n) :
    ∃ W : Submodule k (Vec k n), finrank k W = r ∧ ∀ x ∈ W, x ∈ S → x = 0 := by
  induction r with
  | zero => exact ⟨⊥,finrank_bot ..,fun _ hx _ ↦ hx⟩
  | succ r ih =>
    obtain ⟨U,rank,avoids⟩ := ih (by omega)
    let bad : Set (Vec k n) := {z | ∃ x ∈ S, ∃ w ∈ U, z = x+w}
    obtain ⟨z,good⟩ : ∃ z : Vec k n, z ∉ bad := by
      by_contra! all
      have eq : bad = Set.univ := Set.eq_univ_of_forall all
      have upper := (subspaceSum_dimension S U).trans
        (add_le_add_left (affineDim_le_of_dimAtMost dim) (finrank k U : WithBot ℕ∞))
      change affineDim bad ≤ _ at upper
      rw [eq,affineDim_univ,rank] at upper
      have h : n ≤ b+r := by exact_mod_cast upper
      omega
    have outside : z ∉ U := fun h ↦ good ⟨0,origin,z,h,(zero_add z).symm⟩
    refine ⟨U ⊔ k ∙ z,(Submodule.finrank_sup_span_singleton outside).trans (by rw [rank]),?_⟩
    rintro x hx on
    obtain ⟨w,hw,u,hu,eq⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
    by_cases zero : c=0
    · simp only [zero,zero_smul,add_zero] at eq
      exact avoids x (eq ▸ hw) on
    · refine (good ⟨c⁻¹ • x,scale _ _ on,-(c⁻¹ • w),U.neg_mem (U.smul_mem _ hw),?_⟩).elim
      rw [←eq,smul_add,inv_smul_smul₀ zero]
      abel

end DimensionGrowth
