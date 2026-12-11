/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneSingularHessians
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The affine incidence of a point of the cubic and a singular point whose Hessian kills it has
dimension at most ten. Projectivizing both points gives dimension at most eight. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def singularHessianPairs (F : Poly k n) : Set (Vec k (n+n)) :=
  {z | let x := z ∘ Fin.castAdd n
       let p := z ∘ Fin.natAdd n
       eval x F = 0 ∧ p ∈ singularCone F ∧ (hessian F p) *ᵥ x = 0}

theorem singularHessianPairs_append (F : Poly k n) (x p : Vec k n) :
    Fin.append x p ∈ singularHessianPairs F ↔
      eval x F = 0 ∧ p ∈ singularCone F ∧ (hessian F p) *ᵥ x = 0 := by
  simp only [singularHessianPairs,Set.mem_ofPred_eq,
    show Fin.append x p ∘ Fin.castAdd n = x from funext fun i ↦ Fin.append_left ..,
    show Fin.append x p ∘ Fin.natAdd n = p from funext fun i ↦ Fin.append_right ..]

theorem singularHessianPairs_chart (F : Poly k n) : ∃ U : Chart k (n+n), U.carrier = singularHessianPairs F := by
  let eqn (i : Fin n) : Poly k (n+n) :=
    ∑ j, rename (Fin.natAdd n) (pderiv i (pderiv j F)) * X (j.castAdd n)
  let Y : Chart k n := ⟨[F],[]⟩
  let H : Chart k (n+n) := ⟨List.ofFn eqn,[]⟩
  refine ⟨(Y.product (singularChart F)).meet H,?_⟩
  ext z
  rw [Chart.meet_mem,Chart.product_mem,singularChart_carrier]
  have val (i) : eval z (eqn i) = ((hessian F (z ∘ Fin.natAdd n)) *ᵥ (z ∘ Fin.castAdd n)) i := by
    simp [eqn,hessian,Matrix.mulVec,dotProduct,eval_rename,Function.comp_def]
  have pair : z ∈ H.carrier ↔ (hessian F (z ∘ Fin.natAdd n)) *ᵥ (z ∘ Fin.castAdd n) = 0 := by
    simp only [H,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,List.not_mem_nil,
      false_implies,implies_true,and_true,val,funext_iff,Pi.zero_apply]
  rw [pair]
  simp [Y,Chart.carrier,singularHessianPairs,and_assoc]

private theorem finiteUnion_dim {ι : Type} [Fintype ι] {s d : ℕ} (S : ι → Set (Vec k s))
    (bound : ∀ i, dimAtMost (S i) d) : dimAtMost (⋃ i, S i) d := by
  let e := (Fintype.equivFin ι).symm
  apply dimAtMost_subset _ (dimAtMost_iUnion_fin (S ∘ e) fun i ↦ bound (e i))
  rintro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨e.symm i,by simpa [Function.comp_def] using hi⟩

/-- A nonzero Hessian cuts out a proper subspace in the point variables.
Its kernel in the hyperplane case cannot be contained in an integral cubic. -/
theorem sevenfold_nonzeroHessian_fibre [IsAlgClosed k] {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (p : Vec k 9) (nonzero : hessian F p ≠ 0) :
    dimAtMost {x : Vec k 9 | x ∈ LinearMap.ker (hessian F p).mulVecLin ∧ eval x F = 0} 7 := by
  let A := (hessian F p).mulVecLin
  have notTop : LinearMap.ker A ≠ ⊤ := fun top ↦ nonzero (Matrix.mulVecLin_injective
    ((LinearMap.ker_eq_top.mp top).trans Matrix.mulVecLin_zero.symm))
  have cap := Submodule.finrank_lt notTop
  rw [finrank_fin_fun] at cap
  exact subspaceCut_dimension (d := 7) (LinearMap.ker A) F (Nat.le_of_lt_succ cap)
    (irreducibleCubic_properHyperplane F hom irr _)

private theorem hessianPairs_onChart [IsAlgClosed k] {F : Poly k 9} (V : Chart k 9)
    (d e : ℕ) (base : dimAtMost (singularCone F ∩ V.carrier) d)
    (fibres : ∀ p ∈ V.carrier,
      dimAtMost {x : Vec k 9 | x ∈ LinearMap.ker (hessian F p).mulVecLin ∧ eval x F = 0} e) :
    dimAtMost {z ∈ singularHessianPairs F | z ∘ Fin.natAdd 9 ∈ V.carrier} ((d+e : ℕ) : ℤ) := by
  obtain ⟨U,eq⟩ := singularHessianPairs_chart F
  let T := U.meet (V.pullCoordinates (Fin.natAdd 9))
  have test (z) : z ∈ T.carrier ↔ z ∈ singularHessianPairs F ∧ z ∘ Fin.natAdd 9 ∈ V.carrier := by
    rw [show T = _ from rfl,Chart.meet_mem,eq,Chart.pullCoordinates_mem]
  have he : {z ∈ singularHessianPairs F | z ∘ Fin.natAdd 9 ∈ V.carrier} = T.carrier := Set.ext fun z ↦ (test z).symm
  rw [he]
  obtain ⟨b,hb⟩ := T.exists_bound
  apply incidence_dimension_over_tail T.carrier ⟨_,Chart.complexity_carrier hb⟩ _ base
    (fun z hz ↦ ⟨((test z).mp hz).1.2.1,((test z).mp hz).2⟩)
  intro p
  have tail (x : Vec k 9) : Fin.append x p ∘ Fin.natAdd 9 = p := funext fun i ↦ Fin.append_right ..
  by_cases hp : p ∈ V.carrier
  · apply dimAtMost_subset _ (fibres p hp)
    intro x hx
    have h := (singularHessianPairs_append ..).mp ((test _).mp hx).1
    exact ⟨h.2.2,h.1⟩
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hp (tail x ▸ ((test _).mp hx).2))

/-- The rank-zero, nonzero rank-at-most-one, and rank-at-least-two
strata have vector dimensions at most 1+8, 3+7 and 4+6. -/
theorem sevenfold_singularHessianPairs_dimension [IsAlgClosed k] [CharZero k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (rank : 8 ≤ effective F)
    (small : affineDim (singularCone F) ≤ 4) : dimAtMost (singularHessianPairs F) 10 := by
  classical
  let I := Fin 9 × Fin 9
  let E (a : I) := pderiv a.1 (pderiv a.2 F)
  let P (t : I × I) := E (t.1.1,t.2.1)*E (t.1.2,t.2.2) - E (t.1.1,t.2.2)*E (t.1.2,t.2.1)
  let zero : Chart k 9 := ⟨Finset.univ.toList.map E,[]⟩
  let one (a : I) : Chart k 9 := ⟨Finset.univ.toList.map P,[E a]⟩
  let two (t : I × I) : Chart k 9 := ⟨[],[P t]⟩
  have vals (p : Vec k 9) (t : I × I) : eval p (P t) = hessian F p t.1.1 t.2.1 * hessian F p t.1.2 t.2.2
      - hessian F p t.1.1 t.2.2 * hessian F p t.1.2 t.2.1 := by simp [P,E,hessian]
  have zmem (p : Vec k 9) : p ∈ zero.carrier ↔ hessian F p = 0 := by
    simp only [zero,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_map,Finset.mem_toList,
      Finset.mem_univ,true_implies,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨fun h ↦ Matrix.ext fun i j ↦ h (i,j),fun h a ↦ congrFun (congrFun h a.1) a.2⟩
  have omem (a : I) (p : Vec k 9) : p ∈ (one a).carrier ↔ twoRowMinorsZero (hessian F p) ∧
      hessian F p a.1 a.2 ≠ 0 := by
    simp [one,Chart.carrier,vals,sub_eq_zero,twoRowMinorsZero,I,E,hessian]
  have tmem (t : I × I) (p : Vec k 9) : p ∈ (two t).carrier ↔ eval p (P t) ≠ 0 := by
    simp [two,Chart.carrier]
  let part (V : Chart k 9) := {z ∈ singularHessianPairs F | z ∘ Fin.natAdd 9 ∈ V.carrier}
  have zbase : dimAtMost (singularCone F ∩ zero.carrier) 1 := by
    let D := Fintype.linearCombination k fun i ↦ pderiv i F
    have sub : singularCone F ∩ zero.carrier ⊆ (LinearMap.ker D : Set _) := by
      intro p hp
      change p ∈ LinearMap.ker (Fintype.linearCombination k fun i ↦ pderiv i F)
      rw [← cubicHessianMap_ker hom]
      exact (cubicHessianMap_apply hom p).trans ((zmem p).mp hp.2)
    have rd : effective F + finrank k (LinearMap.ker D) = 9 := (vertex_kernel_rank F).2
    apply dimAtMost_subset sub (Or.inr ⟨_,subspace_affineDim _,?_⟩)
    exact_mod_cast (show finrank k (LinearMap.ker D) ≤ 1 by omega)
  have dz : dimAtMost (part zero) 9 := hessianPairs_onChart zero 1 8 zbase fun _ _ ↦
    dimAtMost_subset (fun _ hx ↦ hx.2) (hypersurface_dimAtMost irr.ne_zero)
  have ones (a : I) : dimAtMost (part (one a)) 10 := by
    have sub : singularCone F ∩ (one a).carrier ⊆ singularLowHessian F :=
      fun p hp ↦ ⟨hp.1,((omem _ p).mp hp.2).1⟩
    apply hessianPairs_onChart _ 3 7 (dimAtMost_subset sub (sevenfold_rankOneSingular_dimension hom rank small))
    intro p hp
    exact sevenfold_nonzeroHessian_fibre hom irr p fun eq ↦ ((omem a p).mp hp).2 (eq ▸ rfl)
  have twos (t : I × I) : dimAtMost (part (two t)) 10 := by
    apply hessianPairs_onChart _ 4 6 (dimAtMost_subset Set.inter_subset_left (dimAtMost_of_affineDim_le _ small))
    intro p hp
    apply sevenfoldSmallSingular_hessianFibre hom small p
    by_contra! low
    exact ((tmem t p).mp hp) ((vals p t).trans (sub_eq_zero.mpr (twoRowMinorsZero_of_rank
      (by omega : (hessian F p).rank ≤ 1) ..)))
  apply dimAtMost_subset _ (dimAtMost_union (d := 10)
    (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost dz).trans (by decide)))
    (dimAtMost_union (finiteUnion_dim _ ones) (finiteUnion_dim _ twos)))
  intro z hz
  let p := z ∘ Fin.natAdd 9
  by_cases hp : hessian F p = 0
  · exact Or.inl ⟨hz,(zmem p).mpr hp⟩
  by_cases all : twoRowMinorsZero (hessian F p)
  · obtain ⟨i,j,ne⟩ : ∃ i j, hessian F p i j ≠ 0 := by by_contra! zero; exact hp (Matrix.ext zero)
    exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨(i,j),hz,(omem _ p).mpr ⟨all,ne⟩⟩))
  obtain ⟨i,h,j,l,ne⟩ : ∃ i h j l, hessian F p i j * hessian F p h l ≠ hessian F p i l * hessian F p h j := by
    simpa only [twoRowMinorsZero,not_forall] using all
  let t : I × I := ((i,h),(j,l))
  exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨t,hz,(tmem t p).mpr ((vals p t).symm ▸ sub_ne_zero.mpr ne)⟩))

/-- Outside a locus of dimension at most seven in the eight-dimensional
cubic cone, the singular vectors in the Hessian kernel have dimension at
most two. No quantitative degree bound is needed for this implication. -/
theorem sevenfold_generalSingularKernel [IsAlgClosed k] [CharZero k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (rank : 8 ≤ effective F)
    (small : affineDim (singularCone F) ≤ 4) :
    ∃ Y : Set (Vec k 9), dimAtMost Y 7 ∧ ∀ x ∉ Y, eval x F = 0 →
      dimAtMost {p ∈ singularCone F | (hessian F x) *ᵥ p = 0} 2 := by
  obtain ⟨U,eq⟩ := singularHessianPairs_chart F
  obtain ⟨b,hb⟩ := U.exists_bound
  obtain ⟨_,cover⟩ := largeFibreCover 9 9 (9+9+b+1) 7 2
  obtain ⟨Y,_,dim,contains⟩ := cover k _ (eq ▸ Chart.complexity_carrier hb)
    (sevenfold_singularHessianPairs_dimension hom irr rank small)
  refine ⟨Y,dim,?_⟩
  intro x out onF
  have fibre : dimAtMost {p : Vec k 9 | Fin.append x p ∈ singularHessianPairs F} 2 :=
    not_not.mp fun big ↦ out (contains big)
  exact dimAtMost_subset (fun p hp ↦ (singularHessianPairs_append ..).mpr
    ⟨onF,hp.1,(cubicHessian_mul_swap hom p x).trans hp.2⟩) fibre

end DimensionGrowth
