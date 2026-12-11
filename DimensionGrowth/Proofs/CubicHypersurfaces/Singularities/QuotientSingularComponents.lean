/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Maximal singular components under a surjective linear presentation.
A maximal component contains whole fibres of the presentation. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

theorem singularCone_surjectivePullback (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    (G : Poly k m) : singularCone (linearPullback L G) = L ⁻¹' singularCone G := by
  ext x
  rw [singular_linearPullback_iff]
  constructor
  · rintro ⟨zero,perp⟩
    refine ⟨zero,fun i ↦ ?_⟩
    have hit := perp (Pi.single i 1) (LinearMap.range_eq_top.mpr onto ▸ Submodule.mem_top)
    change gradientAt G (L x) i = 0
    simpa [dot,Pi.single_apply] using hit
  · rintro ⟨zero,grad⟩
    have van : gradientAt G (L x) = 0 := funext grad
    exact ⟨zero,fun v _ ↦ by simp [van,dot]⟩

private theorem affineDim_nat_of_point [Infinite k] {S : Set (Vec k n)} (p : S.Nonempty) :
    ∃ d : ℕ, affineDim S = d := by
  rcases dimAtMost_of_affineDim_le S ((affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n)) with
    empty | ⟨d,hd,_⟩
  · exact (p.ne_empty empty).elim
  · exact ⟨d,hd⟩

private theorem closedSet_eq_of_topDimension {T W : Set (Vec k n)} {d : ℕ}
    (inside : W ⊆ T) (closed : algebraicSet W) (prime : (vanishingIdeal k T).IsPrime)
    (dim : affineDim W = d) (upper : affineDim T ≤ d) : W = T := by
  apply Set.Subset.antisymm inside
  intro x hx
  apply closed.le
  intro p hp
  by_contra nz
  let I := vanishingIdeal k T
  let J := vanishingIdeal k W
  have le : I ≤ J := vanishingIdeal_anti_mono inside
  have notIn : Ideal.Quotient.mk I p ≠ 0 := fun eq ↦ nz ((Ideal.Quotient.eq_zero_iff_mem.mp eq) x hx)
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le)
    (Ideal.Quotient.factor_surjective le) (mem_nonZeroDivisors_of_ne_zero notIn)
    (show Ideal.Quotient.factor le (Ideal.Quotient.mk I p) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  change affineDim W + 1 ≤ affineDim T at drop
  have bad := drop.trans upper
  rw [dim] at bad
  exact (Nat.not_succ_le_self d) (by exact_mod_cast bad)

private theorem closedCone_preimage (L : Vec k n →ₗ[k] Vec k m) {Z : Set (Vec k m)}
    (closed : closedCone Z) : closedCone (L ⁻¹' Z) := by
  refine ⟨Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _),?_⟩
  · intro x hx
    apply closed.1.le
    intro g hg
    have pull : linearPullback L g ∈ vanishingIdeal k (L ⁻¹' Z) :=
      fun v hv ↦ (eval_linearPullback L v g).trans (hg _ hv)
    exact (eval_linearPullback L x g).symm.trans (hx _ pull)
  · intro a x hx
    change L (a • x) ∈ Z
    rw [map_smul]
    exact closed.2 a _ hx

theorem maxSingularComponent_pullback [Infinite k] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (G : Poly k m) {Z : Set (Vec k m)} (component : maxSingularComponent G Z) :
    maxSingularComponent (linearPullback L G) (L ⁻¹' Z) := by
  refine ⟨closedCone_preimage L component.1,prime_surjection_preimage L onto component.2.1,?_,?_⟩
  · rw [singularCone_surjectivePullback L onto]
    exact Set.preimage_mono component.2.2.1
  · rw [singularCone_surjectivePullback L onto,affineDim_surjection_preimage L onto,
      affineDim_surjection_preimage L onto,component.2.2.2]

/-- Start with an arbitrary maximal component in the original ambient space.
Its image is already closed. Taking its full inverse image recovers the
original component, even when the singular locus has several components. -/
theorem maxSingularComponent_image [Infinite k] (L : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective L) (G : Poly k m) {W : Set (Vec k n)}
    (component : maxSingularComponent (linearPullback L G) W) :
    maxSingularComponent G (L '' W) ∧ L ⁻¹' (L '' W) = W := by
  let I := vanishingIdeal k (L '' W)
  let Z := zeroLocus k I
  have imageIdeal : I = (vanishingIdeal k W).comap (linearPullback L).toRingHom := by
    ext p
    constructor
    · intro hp x hx
      exact (eval_linearPullback L x p).trans (hp _ ⟨x,hx,rfl⟩)
    · intro hp y hy
      obtain ⟨x,hx,rfl⟩ := hy
      exact (eval_linearPullback L x p).symm.trans (hp _ hx)
  have primeI : I.IsPrime := imageIdeal ▸ component.2.1.comap _
  have inZ : L '' W ⊆ Z := zeroLocus_vanishingIdeal_le _
  have idZ : vanishingIdeal k Z = I :=
    (vanishingIdeal_anti_mono inZ).antisymm (le_vanishingIdeal_zeroLocus I)
  have primeZ : (vanishingIdeal k Z).IsPrime := idZ ▸ primeI
  have imageIn : L '' W ⊆ singularCone G := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Set.ext_iff.mp (singularCone_surjectivePullback L onto G) x).mp (component.2.2.1 hx)
  have inSing : Z ⊆ singularCone G := by
    intro y hy
    exact ⟨hy G (fun z hz ↦ (imageIn hz).1),fun i ↦ hy (pderiv i G) (fun z hz ↦ (imageIn hz).2 i)⟩
  have point : W.Nonempty := Set.ne_empty_iff_nonempty.mp fun eq ↦
    component.2.1.ne_top (eq ▸ vanishingIdeal_empty)
  obtain ⟨d,dim⟩ := affineDim_nat_of_point point
  have whole : W = L ⁻¹' Z := by
    apply closedSet_eq_of_topDimension (T := L ⁻¹' Z) (W := W) (fun w hw ↦ inZ ⟨w,hw,rfl⟩) component.1.1
      (prime_surjection_preimage L onto primeZ) dim
    rw [← dim,component.2.2.2,singularCone_surjectivePullback L onto]
    exact affineDim_mono (Set.preimage_mono inSing)
  have eq : L '' W = Z := by rw [whole,Set.image_preimage_eq _ onto]
  have dimZ := component.2.2.2
  rw [whole,singularCone_surjectivePullback L onto,affineDim_surjection_preimage L onto,
    affineDim_surjection_preimage L onto] at dimZ
  obtain ⟨e,he⟩ := affineDim_nat_of_point ((point.image L).mono inZ)
  obtain ⟨f,hf⟩ := affineDim_nat_of_point ((point.image L).mono imageIn)
  rw [he,hf] at dimZ
  have same : e+finrank k L.ker = f+finrank k L.ker := by exact_mod_cast dimZ
  refine ⟨⟨⟨?_,?_⟩,eq ▸ primeZ,imageIn,?_⟩,eq ▸ whole.symm⟩
  · change zeroLocus k (vanishingIdeal k (L '' W)) = L '' W
    exact eq.symm
  · rintro a y ⟨x,hx,rfl⟩
    exact ⟨a • x,component.1.2 a x hx,map_smul L a x⟩
  · rw [eq,he,hf,Nat.add_right_cancel same]

/-- The span of a nonempty cone pulled back by a surjection contains the
entire kernel and has the same ambient codimension as the original span. -/
theorem span_preimage_surjection (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    {Z : Set (Vec k m)} (zero : 0 ∈ Z) :
    Submodule.span k (L ⁻¹' Z) = (Submodule.span k Z).comap L ∧
    finrank k (Submodule.span k (L ⁻¹' Z)) = finrank k (Submodule.span k Z) + finrank k L.ker := by
  let U := Submodule.span k (L ⁻¹' Z)
  have ker : L.ker ≤ U := fun x hx ↦ Submodule.subset_span (show L x ∈ Z from (show L x = 0 from hx) ▸ zero)
  have im : U.map L = Submodule.span k Z := by
    rw [show U = _ from rfl,Submodule.map_span,Set.image_preimage_eq _ onto]
  have h := (L.comp U.subtype).finrank_range_add_finrank_ker
  have kEq : (L.comp U.subtype).ker = L.ker.comap U.subtype := by ext; rfl
  rw [LinearMap.range_comp,Submodule.range_subtype,im,kEq,(Submodule.comapSubtypeEquivOfLe ker).finrank_eq] at h
  refine ⟨?_,h.symm⟩
  rw [← im,Submodule.comap_map_eq,sup_eq_left.mpr ker]

end DimensionGrowth
