/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import Mathlib.RingTheory.Nullstellensatz

/-! The scroll predicate in MIN includes blocks of length zero. The two
standard charts on its base give affine dimension at most r+1 for r
blocks. In codimension two this bounds the sum of the block lengths by
three and the number of positive blocks by three. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {n r : ℕ}

/-- The unclosed scroll parametrization in the original coordinates. -/
def scrollParameters (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)) :
    Set (Vec k n) :=
  {x | ∃ (s t : k) (u : Vec k r), ∀ i j,
    L x i j=u i*s^(a i-j.val)*t^j.val}

private theorem scrollParameter_dimension (a : Fin r → ℕ)
    (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)) :
    dimAtMost (scrollParameters a L) (r+1:ℕ) := by
  classical
  let I := Σ i : Fin r, Fin (a i+1)
  let o := (Fintype.equivFin I).symm
  let E := (L.trans (LinearEquiv.piCurry k (fun i (_ : Fin (a i+1)) ↦ k)).symm).trans
    (LinearEquiv.funCongrLeft k k o)
  let p : Poly k (r+1) := X ((0 : Fin 1).natAdd r)
  let Q (rev : Bool) (j : Fin (Fintype.card I)) : Poly k (r+1) :=
    X ((o j).1.castAdd 1) * p^(if rev then a (o j).1-(o j).2.val else (o j).2.val)
  let U (rev : Bool) := parametrizedImage (Set.univ : Set (Vec k r)) (Q rev)
  have size (rev) : dimAtMost (U rev) (r+1:ℕ) := by
    apply dimAtMost_of_affineDim_le
    exact (parametrizedImage_dimension (Set.univ : Set (Vec k r)) (Q rev)).trans (by simp [affineDim_univ])
  have cover (x : Vec k n) (hx : x∈scrollParameters a L) : E x∈U false ∪ U true := by
    obtain ⟨s,t,u,values⟩ := hx
    by_cases nz : s=0
    · refine Or.inr ⟨fun i ↦ u i*t^(a i),Set.mem_univ _,fun _ : Fin 1 ↦ (0:k),?_⟩
      funext j
      simp only [Q,p,ite_true,map_mul,map_pow,eval_X,Fin.append_left,Fin.append_right]
      change u (o j).1*t^a (o j).1*0^(a (o j).1-(o j).2.val)=L x (o j).1 (o j).2
      rw [values,nz]
      by_cases last : (o j).2.val=a (o j).1
      · rw [last,Nat.sub_self,pow_zero,mul_one,mul_one]
      · have lt : (o j).2.val<a (o j).1 := by have := (o j).2.isLt;omega
        rw [zero_pow (Nat.sub_ne_zero_of_lt lt),mul_zero,mul_zero,zero_mul]
    · refine Or.inl ⟨fun i ↦ u i*s^(a i),Set.mem_univ _,fun _ : Fin 1 ↦ t/s,?_⟩
      funext j
      simp only [Q,p,map_mul,map_pow,eval_X,Fin.append_left,Fin.append_right]
      change u (o j).1*s^a (o j).1*(t/s)^(o j).2.val=L x (o j).1 (o j).2
      rw [values,div_pow]
      have eq := Nat.sub_add_cancel (Nat.le_of_lt_succ (o j).2.isLt)
      have split : s^a (o j).1=s^(a (o j).1-(o j).2.val)*s^(o j).2.val := by rw [←pow_add,eq]
      rw [split]
      field_simp [nz]
  apply dimAtMost_of_affineDim_le
  exact (linearImage_dimension_le (U false ∪ U true) (scrollParameters a L) E.toLinearMap E.symm.toLinearMap
    cover (fun x _ ↦ E.symm_apply_apply x)).trans (affineDim_le_of_dimAtMost (dimAtMost_union (size false) (size true)))

omit [Infinite k] in
private theorem scrollAmbientRank (a : Fin r → ℕ)
    (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k)) : n=(∑ i, a i)+r := by
  simpa only [finrank_fin_fun,finrank_pi_fintype,finrank_self,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] using L.finrank_eq

/-- The dimension of the two scroll charts bounds the sum of the block
degrees by the codimension plus one, also when zero blocks occur. -/
theorem scroll_blockDegreeBound {S : Set (Vec k n)} {c : ℕ} (width : c ≤ n)
    (dim : affineDim S = ↑(n-c)) (a : Fin r → ℕ)
    (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))
    (repr : S = zeroLocus k (vanishingIdeal k (scrollParameters a L))) :
    n = (∑ i, a i) + r ∧ (∑ i, a i) ≤ c+1 := by
  let T := scrollParameters a L
  have same : vanishingIdeal k S = vanishingIdeal k T := by
    rw [repr]
    exact le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le T)) (le_vanishingIdeal_zeroLocus _)
  have dims : affineDim S = affineDim T := congrArg (fun I : Ideal (Poly k n) ↦ ringKrullDim (Poly k n ⧸ I)) same
  have upper := affineDim_le_of_dimAtMost (scrollParameter_dimension a L)
  rw [←dims,dim] at upper
  have lower : n-c ≤ r+1 := by exact_mod_cast upper
  exact ⟨scrollAmbientRank a L, by have := scrollAmbientRank a L; omega⟩

/-- Any scroll representation of a cone of affine dimension n−2 has
at most three positive blocks. Translation in any of the zero blocks
preserves the closed cone, including its boundary. -/
theorem codimTwoScroll_blockBounds {S : Set (Vec k n)} (hn : 2≤n) (dim : affineDim S=↑(n-2))
    (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))
    (repr : S=zeroLocus k (vanishingIdeal k (scrollParameters a L))) :
    (∑ i, a i)≤3 ∧ (Finset.univ.filter fun i ↦ 0<a i).card≤3 ∧
      ∀ v : Vec k n, (∀ i, 0<a i → L v i=0) → ∀ x∈S, x+v∈S := by
  classical
  let T := scrollParameters a L
  have length := (scroll_blockDegreeBound hn dim a L repr).2
  refine ⟨length,?_,?_⟩
  · calc
      (Finset.univ.filter fun i ↦ 0<a i).card = ∑ i∈(Finset.univ.filter fun i ↦ 0<a i), 1 := by simp
      _ ≤ ∑ i∈(Finset.univ.filter fun i ↦ 0<a i), a i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, a i := Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ 3 := length
  · intro v fixed x hx
    have move (z : Vec k n) (hz : z∈T) : z+v∈T := by
      obtain ⟨s,t,u,eq⟩ := hz
      refine ⟨s,t,fun i ↦ if a i=0 then u i+L v i 0 else u i,?_⟩
      intro i j
      by_cases zero : a i=0
      · have jj : j.val=0 := by have := j.isLt;omega
        have ji : j=0 := Fin.ext jj
        simp [map_add,eq,zero,ji]
      · have pos := Nat.pos_of_ne_zero zero
        simp [map_add,eq,zero,fixed i pos]
    rw [repr] at hx ⊢
    intro f hf
    have vanish : affineTranslate v f∈vanishingIdeal k T := fun z hz ↦ (affineTranslate_eval v z f).trans (hf _ (move z hz))
    exact (affineTranslate_eval v x f).symm.trans (hx _ vanish)

/-- The zero blocks give a vector space of vertex translations of
dimension at least n−6 for every codimension-two scroll. -/
theorem codimTwoScroll_translationSpace {S : Set (Vec k n)} (hn : 2≤n)
    (dim : affineDim S=↑(n-2)) (model : scroll S) :
    ∃ U : Submodule k (Vec k n), n≤finrank k U+6 ∧ ∀ v∈U, ∀ x∈S, x+v∈S := by
  classical
  obtain ⟨r,a,L,repr⟩ := model
  change S=zeroLocus k (vanishingIdeal k (scrollParameters a L)) at repr
  obtain ⟨sumBound,positive,translate⟩ := codimTwoScroll_blockBounds hn dim a L repr
  let Z := {i : Fin r // a i=0}
  let put : (Z → k) →ₗ[k] ((i : Fin r) → Fin (a i+1) → k) :=
    { toFun := fun u i _ ↦ if hz : a i=0 then u ⟨i,hz⟩ else 0
      map_add' := by
        intro u w
        funext i j
        by_cases h : a i=0 <;> simp [h]
      map_smul' := by
        intro c u
        funext i j
        by_cases h : a i=0 <;> simp [h] }
  let M := L.symm.toLinearMap.comp put
  have inj : Function.Injective M := by
    intro u w eq
    funext i
    have v := congrArg (fun z ↦ L z i.val 0) eq
    simpa [M,put,i.property] using v
  refine ⟨M.range,?_,?_⟩
  · have total := scrollAmbientRank a L
    have rank : finrank k M.range=Fintype.card Z := (LinearMap.finrank_range_of_inj inj).trans (finrank_pi k)
    have partition : Fintype.card Z+(Finset.univ.filter fun i ↦ 0<a i).card=r := by
      simpa [Z,Fintype.card_subtype,Nat.pos_iff_ne_zero] using
        (Finset.univ : Finset (Fin r)).card_filter_add_card_filter_not (fun i ↦ a i=0)
    omega
  · rintro _ ⟨u,rfl⟩
    apply translate
    intro i hi
    ext j
    simp [M,put,ne_of_gt hi]

end DimensionGrowth
