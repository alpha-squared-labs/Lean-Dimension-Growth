/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankOnCubic
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Statements.Local

/-! The incidence of original displacements with a nonzero Hessian
kernel on the cubic. The first block is the displacement h, the second
is the point x of the cubic. The zero Hessian is removed in x. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem complexity.pullCoordinates {m n b : ℕ} {S : Set (Vec k n)} (cs : complexity S b)
    (a : Fin n → Fin m) : complexity {z | z ∘ a ∈ S} (m+b) := by
  obtain ⟨_,charts,size,bounds,eq⟩ := cs
  refine ⟨by omega,charts.map (fun U ↦ U.pullCoordinates a),by simpa using size.trans (Nat.le_add_left ..),?_,?_⟩
  · intro U hU
    obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hU
    have p := Chart.bounded_pullCoordinates (bounds V hv) a
    exact ⟨p.1.trans (Nat.le_add_left ..),fun f hf ↦ (p.2 f hf).trans (Nat.le_add_left ..)⟩
  · ext z
    simp only [eq,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨U,hU,hz⟩
      exact ⟨U.pullCoordinates a,List.mem_map.mpr ⟨U,hU,rfl⟩,(Chart.pullCoordinates_mem ..).mpr hz⟩
    · rintro ⟨V,hV,hz⟩
      obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hV
      exact ⟨U,hU,(Chart.pullCoordinates_mem ..).mp hz⟩

def polarKernelPairs (F : Poly k n) : Set (Vec k (n+n)) :=
  {z | eval (back z) F=0 ∧ 0<(hessian F (back z)).rank ∧ hessian F (back z) *ᵥ front z=0}

theorem polarKernelPairs_complexity {F : Poly k n} (hom : F.IsHomogeneous 3) :
    ∃ b, complexity (polarKernelPairs F) b := by
  let eqn (i : Fin n) : Poly k (n+n) :=
    ∑ j, rename (Fin.natAdd n) (pderiv i (pderiv j F)) * X (j.castAdd n)
  let U : Chart k (n+n) := ⟨rename (Fin.natAdd n) F :: List.ofFn eqn,[]⟩
  have val (z : Vec k (n+n)) (i : Fin n) :
      eval z (eqn i)=(hessian F (back z) *ᵥ front z) i := by
    simp only [eqn,map_sum,map_mul,eval_rename,eval_X,hessian,Matrix.of_apply,Matrix.mulVec,dotProduct]
    rfl
  have mem (z : Vec k (n+n)) : z∈U.carrier ↔ eval (back z) F=0 ∧ hessian F (back z) *ᵥ front z=0 := by
    have tailEq : z ∘ Fin.natAdd n = (back z : Vec k n) := rfl
    simp [U,Chart.carrier,eval_rename,tailEq,funext_iff,val]
  obtain ⟨u,hu⟩ := U.exists_bound
  obtain ⟨a,small⟩ := hessianRankLt_complexity n 1
  obtain ⟨b,neg⟩ := constructibleComplement_bound n a
  have high := (neg k _ (small k F hom)).pullCoordinates (Fin.natAdd n)
  refine ⟨_,(show polarKernelPairs F = U.carrier ∩ {z | z ∘ Fin.natAdd n ∈
      ({x | (hessian F x).rank<1} : Set (Vec k n))ᶜ} from ?_) ▸ (Chart.complexity_carrier hu).inter high⟩
  ext z
  rw [Set.mem_inter_iff,mem]
  change (_ ∧ 0<_ ∧ _) ↔ (_ ∧ _) ∧ ¬ (hessian F (back z)).rank < 1
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.2⟩,Nat.not_lt.mpr h.2.1⟩,
    fun h ↦ ⟨h.1.1,Nat.not_lt.mp h.2,h.1.2⟩⟩

/-- At rank i+1 the point x costs at most e+i dimensions and the
displacement h costs n−i−1. -/
theorem polarKernelPairs_dimension [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) {e : ℕ} (sing : affineDim (singularCone F) ≤ e) :
    dimAtMost (polarKernelPairs F) (e+(n-1) : ℕ) := by
  classical
  let T (i : Fin n) := {z ∈ polarKernelPairs F | (hessian F (back z)).rank=i.val+1}
  obtain ⟨b,ck⟩ := polarKernelPairs_complexity hom
  have fits (i : Fin n) : dimAtMost (T i) (e+(n-1) : ℕ) := by
    obtain ⟨a,lo⟩ := hessianRankLt_complexity n (i.val+1)
    obtain ⟨c,neg⟩ := constructibleComplement_bound n a
    obtain ⟨d,hi⟩ := hessianRankLt_complexity n (i.val+2)
    have crt := ((hi k F hom).inter (neg k _ (lo k F hom))).pullCoordinates (Fin.natAdd n)
    have eq : T i=polarKernelPairs F ∩ {z | z ∘ Fin.natAdd n ∈
        {x | (hessian F x).rank < i.val+2} ∩ ({x | (hessian F x).rank < i.val+1} : Set (Vec k n))ᶜ} := by
      ext z
      let r := (hessian F (back z)).rank
      change (z∈polarKernelPairs F ∧ r=i.val+1) ↔ z∈polarKernelPairs F ∧ r < i.val+2 ∧ ¬ r < i.val+1
      constructor
      · rintro ⟨hz,rank⟩
        exact ⟨hz,by omega,by omega⟩
      · rintro ⟨hz,hi,lo⟩
        exact ⟨hz,by omega⟩
    have num : (e+i.val)+(n-(i.val+1))=e+(n-1) := by omega
    rw [←num]
    apply incidence_dimension_over_tail (T i) ⟨_,eq ▸ ck.inter crt⟩
      {x | eval x F=0 ∧ (hessian F x).rank ≤ i.val+1}
      (dimAtMost_of_affineDim_le _ (cubicHessianOnZero_dimension hom sing i.val))
    · exact fun z hz ↦ ⟨hz.1.1,hz.2.le⟩
    intro x
    by_cases rank : (hessian F x).rank=i.val+1
    · let A := (hessian F x).mulVecLin
      have dims := A.finrank_range_add_finrank_ker
      rw [finrank_fin_fun,show finrank k A.range=(hessian F x).rank from Matrix.finrank_range_mulVecLin _] at dims
      have dk : finrank k A.ker=n-(i.val+1) := by omega
      have cap : dimAtMost (A.ker : Set (Vec k n)) (n-(i.val+1) : ℕ) :=
        Or.inr ⟨_,subspace_affineDim A.ker,by rw [dk]⟩
      apply dimAtMost_subset _ cap
      intro h hz
      change hessian F x *ᵥ h=0
      simpa only [show back (Fin.append h x)=x from funext (Fin.append_right h x),
        show front (Fin.append h x)=h from funext (Fin.append_left h x)] using hz.1.2.2
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun h hz ↦
        rank (by simpa only [show back (Fin.append h x)=x from funext (Fin.append_right h x)] using hz.2))
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin T fits)
  intro z hz
  have positive := hz.2.1
  have cap := (hessian F (back z)).rank_le_width
  refine Set.mem_iUnion.mpr ⟨⟨(hessian F (back z)).rank-1,by omega⟩,hz,by dsimp;omega⟩

end DimensionGrowth
