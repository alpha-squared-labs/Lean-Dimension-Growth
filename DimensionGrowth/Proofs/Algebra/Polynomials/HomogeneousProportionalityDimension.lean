/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import Mathlib.RingTheory.Nullstellensatz

/-! Dimension bounds for proportional homogeneous equations of different
degrees. A new coordinate homogenizes the proportionality scalar. Cutting
the resulting cone by its zero coordinate puts every component into the
common zero set of the higher-degree equations. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem homogeneousCone_dimension_of_firstCut (E : Set (Poly k (n+1)))
    (graded : ∀ g∈E, ∃ a, g.IsHomogeneous a) (S : Set (Vec k n)) (dim : dimAtMost S d)
    (cut : ∀ z∈zeroLocus k (Ideal.span E), z 0=0 → z ∘ Fin.succ∈S) :
    dimAtMost (zeroLocus k (Ideal.span E)) (d+1:ℕ) := by
  let I := Ideal.span E
  have hom : I.IsHomogeneous (homogeneousSubmodule (Fin (n+1)) k) := Ideal.homogeneous_span _ E graded
  have incl : I ≤ vanishingIdeal k (zeroLocus k I) := le_vanishingIdeal_zeroLocus I
  apply dimAtMost_of_affineDim_le
  apply (ringKrullDim_le_of_surjective (Ideal.Quotient.factor incl) (Ideal.Quotient.factor_surjective incl)).trans
  apply quotientDimension_of_components I
  intro P hP
  have hp := homogeneous_minimal_prime hom hP
  let O := vanishingIdeal k ({0} : Set (Vec k (n+1)))
  have through : P ≤ O := by
    intro f hf
    apply (mem_vanishingIdeal_singleton_iff _ _).mpr
    change eval 0 f=0
    rw [eval_zero]
    by_contra nz
    have const := homogeneousComponent_mem_of_mem hp hf 0
    rw [homogeneousComponent_zero] at const
    exact hP.isPrime.ne_top (P.eq_top_of_isUnit_mem const ((isUnit_iff_ne_zero.mpr nz).map C))
  have atOrigin : X (0:Fin (n+1))∈O := (mem_vanishingIdeal_singleton_iff _ _).mpr (eval_X ..)
  obtain ⟨J,prime,sub,mem,lower⟩ := successiveCuts_dimension O [X 0] (by simpa using atOrigin) P hP.isPrime through
  have : J.IsPrime := prime
  let pr : Vec k (n+1) →ₗ[k] Vec k n := LinearMap.pi fun i ↦ LinearMap.proj i.succ
  let inc : Vec k n →ₗ[k] Vec k (n+1) := LinearMap.pi (Fin.cons 0 (fun i ↦ LinearMap.proj i))
  have head (z) (hz : z∈zeroLocus k J) : z 0=0 := (eval_X ..).symm.trans (hz _ (mem _ List.mem_cons_self))
  have smaller := linearImage_dimension_le S (zeroLocus k J) pr inc
    (fun z hz ↦ cut z (zeroLocus_anti_mono (hP.le.trans sub) hz) (head z hz)) (by
      intro z hz
      funext j
      cases j using Fin.cases with
      | zero => exact (head z hz).symm
      | succ j => rfl)
  change ringKrullDim (_ ⧸ vanishingIdeal k (zeroLocus k J)) ≤ _ at smaller
  rw [IsPrime.vanishingIdeal_zeroLocus] at smaller
  simp only [List.length_singleton,Nat.cast_one] at lower
  simpa only [Nat.cast_add,Nat.cast_one] using lower.trans (add_le_add_left (smaller.trans (affineDim_le_of_dimAtMost dim)) 1)

/-- On a homogeneous base, the locus where the higher-degree forms
U are a common scalar multiple of the lower-degree forms V has dimension
at most one more than the locus U=0. The two degrees must differ by a
positive integer. The zero scalar is included. -/
theorem homogeneousProportionality_dimension {ι : Type} (G : Set (Poly k n))
    (graded : ∀ g∈G, ∃ t, g.IsHomogeneous t) (U V : ι → Poly k n) {a r : ℕ}
    (positive : 0<r) (high : ∀ i, (U i).IsHomogeneous (r+a)) (low : ∀ i, (V i).IsHomogeneous a)
    (dim : dimAtMost {x | (∀ g∈G, eval x g=0) ∧ ∀ i, eval x (U i)=0} d) :
    dimAtMost {x | (∀ g∈G, eval x g=0) ∧ ∃ c : k, ∀ i, eval x (U i)=c*eval x (V i)} (d+1:ℕ) := by
  let p := rename (Fin.succ : Fin n → Fin (n+1)) (R:=k)
  let T (i : ι) := p (U i) - X 0 ^ r * p (V i)
  let E := p '' G ∪ Set.range T
  have hom : ∀ g∈E, ∃ t, g.IsHomogeneous t := by
    rintro _ (⟨g,hg,rfl⟩|⟨i,rfl⟩)
    · obtain ⟨t,ht⟩ := graded g hg
      exact ⟨t,ht.rename_isHomogeneous⟩
    · exact ⟨r+a,(high i).rename_isHomogeneous.sub ((isHomogeneous_X_pow ..).mul (low i).rename_isHomogeneous)⟩
  have locus (z : Vec k (n+1)) : z∈zeroLocus k (Ideal.span E) ↔
      (∀ g∈G,eval (z ∘ Fin.succ) g=0) ∧ ∀ i,eval (z ∘ Fin.succ) (U i)=z 0^r*eval (z ∘ Fin.succ) (V i) := by
    rw [zeroLocus_span]
    change (∀ g∈E, eval z g=0) ↔ _
    change (∀ g∈p '' G ∪ Set.range T, eval z g=0) ↔ _
    rw [Set.forall_mem_union,Set.forall_mem_image,Set.forall_mem_range]
    simp only [p,T,eval_rename,map_sub,map_mul,map_pow,eval_X,sub_eq_zero]
  have cone := homogeneousCone_dimension_of_firstCut E hom _ dim (by
    intro z hz h0
    obtain ⟨base,eq⟩ := (locus z).mp hz
    exact ⟨base,fun i ↦ by simpa [h0,zero_pow positive.ne'] using eq i⟩)
  apply dimAtMost_subset _ (coordinateImage_dimAtMost cone Fin.succ)
  rintro x ⟨base,c,eq⟩
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c positive
  have tail : (Fin.cons b x : Vec k (n+1)) ∘ Fin.succ=x := rfl
  exact ⟨Fin.cons b x,(locus _).mpr ⟨tail.symm ▸ base,by simpa only [tail,Fin.cons_zero,hb] using eq⟩,tail⟩

end DimensionGrowth
