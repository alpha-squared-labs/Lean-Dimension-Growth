/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Dimension of the parameters of hyperplanes that leave the full
positive dimension of a constructible set intact. The offset is one of the
parameters. Every such hyperplane contains two distinct points of a top
component, imposing two independent equations on its parameters. -/
@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

def topTwistHyperplaneCut {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n))
    (v : Vec K (n+1)) : Set (Vec K n) := {x | x∈S ∧ dot (front v) x=v (Fin.last n)}

private def throughPoint {K : Type} [Field K] {n : ℕ} (x : Vec K n) : Vec K (n+1) →ₗ[K] K :=
  ((dotProductEquiv K (Fin n) x).comp (LinearMap.funLeft K K (Fin.castAdd 1)))-LinearMap.proj (Fin.last n)

private theorem throughPoint_apply {K : Type} [Field K] {n : ℕ} (x : Vec K n) (v : Vec K (n+1)) :
    throughPoint x v=dot (front v) x-v (Fin.last n) := by
  change x ⬝ᵥ front v-_=_
  rw [dotProduct_comm]
  rfl

private theorem throughTwoPoints_dimension {K : Type} [Field K] [Infinite K] {n : ℕ}
    (x y : Vec K (n+1)) (ne : x≠y) :
    dimAtMost {v : Vec K ((n+1)+1) | throughPoint x v=0 ∧ throughPoint y v=0} n := by
  let L := LinearMap.pi (![throughPoint x,throughPoint y] : Fin 2 → Vec K ((n+1)+1) →ₗ[K] K)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have onto : Function.Surjective L := by
    intro z
    let a := (z 0-z 1)/(x i-y i)
    let u : Vec K (n+1) := Pi.single i a
    let t := a*x i-z 0
    let v := Fin.append u (fun _ : Fin 1 ↦ t)
    have hfront : front v=u := funext (Fin.append_left u _)
    have hlast : v (Fin.last (n+1))=t := Fin.append_right u _ (0 : Fin 1)
    have hu (p : Vec K (n+1)) : dot u p=a*p i := by
      change (Pi.single i a) ⬝ᵥ p=_
      rw [single_dotProduct]
    refine ⟨v,?_⟩
    funext j
    fin_cases j
    · change throughPoint x v=z 0
      rw [throughPoint_apply,hfront,hlast,hu]
      dsimp only [t];ring
    · change throughPoint y v=z 1
      rw [throughPoint_apply,hfront,hlast,hu]
      have h : a*(x i-y i)=z 0-z 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hi)
      dsimp only [t];linear_combination -h
  have rank := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have sub : {v | throughPoint x v=0 ∧ throughPoint y v=0} ⊆ (LinearMap.ker L : Set _) := by
    intro v hv
    change L v=0
    funext j
    fin_cases j
    · exact hv.1
    · exact hv.2
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono sub).trans ((subspace_affineDim _).le.trans (by exact_mod_cast (show finrank K (LinearMap.ker L)≤n by omega)))

/-- The ambient dimension of the set of all (normal,offset) parameters is
n+2. Keeping the full positive dimension imposes codimension at least two,
for any bounded or unbounded set and even for a reducible closure. -/
theorem topTwist_fullCutDimension {K : Type} [Field K] [IsAlgClosed K] {n d : ℕ}
    (S : Set (Vec K (n+1))) (cap : dimAtMost S d) (pos : 0<d) :
    dimAtMost {v | affineDim (topTwistHyperplaneCut S v)=d} n := by
  have cap' := affineDim_le_of_dimAtMost cap
  by_cases dim : affineDim S=d
  · let T := {C : Set (Vec K (n+1)) // topComponent S C d}
    let : Finite T := (fourier_topComponents_finite S dim).to_subtype
    let : Fintype T := Fintype.ofFinite T
    have two (C : T) : ∃ x∈C.val,∃ y∈C.val,x≠y := by
      by_contra! same
      have finite : C.val.Finite := Set.Subsingleton.finite same
      have h := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)
      rw [C.property.2.2.1] at h
      exact (not_le_of_gt pos) (by exact_mod_cast h)
    choose x hx y hy different using two
    let loci (i : Fin (Fintype.card T)) : Set (Vec K ((n+1)+1)) :=
      let C := (Fintype.equivFin T).symm i
      {v | throughPoint (x C) v=0 ∧ throughPoint (y C) v=0}
    apply dimAtMost_subset (T:=⋃ i,loci i) _ (dimAtMost_iUnion_fin loci
      (fun i ↦ throughTwoPoints_dimension _ _ (different ((Fintype.equivFin T).symm i))))
    intro v hv
    let U := topTwistHyperplaneCut S v
    obtain ⟨C,top,inside⟩ := level_topComponent (S:=S) (U:=U) (fun _ hh ↦ hh.1) hv pos
    let A : T := ⟨C,top⟩
    let P := linForm (front v)-MvPolynomial.C (v (Fin.last (n+1)))
    have van : P∈vanishingIdeal K U := by
      intro u hu
      change eval u P=0
      simpa [P,linForm,dot,sub_eq_zero] using hu.2
    have kill (u : Vec K (n+1)) (hu : u∈C) : throughPoint u v=0 := by
      rw [throughPoint_apply]
      have h : eval u P=0 := inside hu P van
      simpa [P,linForm,dot] using h
    refine Set.mem_iUnion.mpr ⟨(Fintype.equivFin T) A,?_⟩
    simpa only [loci,Equiv.symm_apply_apply,Set.mem_ofPred_eq] using And.intro (kill _ (hx A)) (kill _ (hy A))
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v h
    exact dim (cap'.antisymm (h ▸ affineDim_mono (show topTwistHyperplaneCut S v⊆S from fun _ hu ↦ hu.1)))

end DimensionGrowth
