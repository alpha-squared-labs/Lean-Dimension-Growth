/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreReductionTests
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! Tests in the coefficient ring which preserve the dimension of a
geometric chart across changes of characteristic. The projected charts
and the coefficients tested are fixed before either field is chosen. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {R : Type} [CommRing R] {n s m : ℕ}

private theorem projectedChartTests (u : Poly R n) (G : Fin s → Poly R n) (a : Fin m → Fin n) :
    ∃ T : PrimeSpectrum.ConstructibleSetData (Poly R m),
      ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : R →+* k) (z : Vec k m),
        (∃ x : Vec k n, ((∀ j, eval₂ φ x (G j) = 0) ∧ eval₂ φ x u ≠ 0) ∧ x ∘ a = z) ↔
        ∃ W ∈ T, (∀ j, eval z (map φ (W.g j)) = 0) ∧ eval z (map φ W.f) ≠ 0 := by
  let eqs : Fin (s+m) → Poly (Poly R m) n := Fin.append (fun j ↦ map C (G j))
    (fun j ↦ X (a j) - C (X j))
  obtain ⟨T,test⟩ := chart_elimination_over_parameters (map C u) eqs
  refine ⟨T,?_⟩
  intro k _ _ φ z
  let ev := eval₂Hom φ z
  have comp : ev.comp C = φ := RingHom.ext fun _ ↦ eval₂_C ..
  have coordinate (x : Vec k n) (j : Fin m) :
      eval₂ ev x (X (a j) - C (X j)) = x (a j) - z j := by
    change eval₂Hom ev x _ = _
    simp [ev]
  rw [show (∃ W ∈ T, (∀ j, eval z (map φ (W.g j)) = 0) ∧ eval z (map φ W.f) ≠ 0) =
    (∃ W ∈ T, (∀ j, ev (W.g j) = 0) ∧ ev W.f ≠ 0) by simp only [eval_map]; rfl, ← test k ev]
  apply exists_congr
  intro x
  simp only [eqs,Fin.forall_fin_add,Fin.append_left,Fin.append_right,coordinate,sub_eq_zero,eval₂_map,comp]
  rw [funext_iff]
  tauto

private theorem projectedRelation_iff {k : Type} [Field k] [Infinite k] (S : Set (Vec k n))
    (a : Fin m → Fin n) (T : PrimeSpectrum.ConstructibleSetData (Poly R m)) (φ : R →+* k)
    (cover : ∀ z : Vec k m, (∃ x ∈ S, x ∘ a = z) ↔
      ∃ W ∈ T, (∀ j, eval z (map φ (W.g j)) = 0) ∧ eval z (map φ W.f) ≠ 0) :
    (∃ P : Poly k m, P ≠ 0 ∧ ∀ x ∈ S, eval (x ∘ a) P = 0) ↔
      ∀ W ∈ T, map φ W.f = 0 ∨ ∃ j, map φ (W.g j) ≠ 0 := by
  constructor
  · rintro ⟨P,nz,van⟩ W hW
    by_contra! bad
    apply mul_ne_zero nz bad.1
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_zero]
    by_cases hz : eval z (map φ W.f) = 0
    · rw [hz,mul_zero]
    obtain ⟨x,hx,rfl⟩ := (cover z).mpr ⟨W,hW,fun j ↦ by rw [bad.2 j,map_zero],hz⟩
    rw [van x hx,zero_mul]
  · intro bad
    have each (W : ↥T) : ∃ P : Poly k m, P ≠ 0 ∧ ∀ z : Vec k m,
        (∀ j, eval z (map φ (W.val.g j)) = 0) → eval z (map φ W.val.f) ≠ 0 → eval z P = 0 := by
      rcases bad _ W.property with empty | ⟨j,nz⟩
      · exact ⟨1,one_ne_zero,fun z _ hz ↦ (hz (by rw [empty,map_zero])).elim⟩
      · exact ⟨_,nz,fun _ eq _ ↦ eq j⟩
    choose P nz vanish using each
    refine ⟨∏ W, P W,Finset.prod_ne_zero_iff.mpr (fun W _ ↦ nz W),?_⟩
    intro x hx
    obtain ⟨W,hW,eq,hunit⟩ := (cover (x ∘ a)).mp ⟨x,hx,rfl⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨W,hW⟩ : ↥T)) (vanish _ _ eq hunit)

private theorem map_zero_of_coeffPattern (P : Poly R m) {k l : Type} [Field k] [Field l]
    (φ : R →+* k) (ψ : R →+* l)
    (same : ∀ c ∈ P.support.image P.coeff, φ c = 0 ↔ ψ c = 0) :
    map φ P = 0 ↔ map ψ P = 0 := by
  have per (v) : φ (P.coeff v) = 0 ↔ ψ (P.coeff v) = 0 := by
    by_cases h : v ∈ P.support
    · exact same _ (Finset.mem_image_of_mem _ h)
    simp [notMem_support_iff.mp h]
  simp only [MvPolynomial.ext_iff,coeff_map,AddMonoidAlgebra.coeff_zero]
  exact forall_congr' per

/-- The dimension bound for a system with one open condition is
determined by finitely many vanishing tests in its coefficient ring. -/
theorem chartDimension_reductionTests (u : Poly R n) (G : Fin s → Poly R n) (d : ℕ) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ t ∈ H, φ t = 0 ↔ ψ t = 0) →
      (dimAtMost {x | (∀ j, eval₂ φ x (G j) = 0) ∧ eval₂ φ x u ≠ 0} d ↔
       dimAtMost {x | (∀ j, eval₂ ψ x (G j) = 0) ∧ eval₂ ψ x u ≠ 0} d) := by
  let I := Fin (d+1) → Fin n
  choose T proj using fun a : I ↦ projectedChartTests u G a
  let polys (W : PrimeSpectrum.BasicConstructibleSetData (Poly R (d+1))) :=
    insert W.f (Finset.univ.image W.g)
  let H (a : I) := (T a).biUnion fun W ↦ (polys W).biUnion fun P ↦ P.support.image P.coeff
  refine ⟨Finset.univ.biUnion H,?_⟩
  intro k l _ _ _ _ φ ψ same
  let S {L : Type} [Field L] (h : R →+* L) := {x | (∀ j, eval₂ h x (G j) = 0) ∧ eval₂ h x u ≠ 0}
  have relation (a : I) : (∃ P : Poly k (d+1), P ≠ 0 ∧ ∀ x ∈ S φ, eval (x ∘ a) P = 0) ↔
      ∃ P : Poly l (d+1), P ≠ 0 ∧ ∀ x ∈ S ψ, eval (x ∘ a) P = 0 := by
    rw [projectedRelation_iff _ a (T a) φ (proj a k φ),projectedRelation_iff _ a (T a) ψ (proj a l ψ)]
    apply forall_congr'
    intro W
    apply forall_congr'
    intro hW
    have eq (P) (mem : P ∈ polys W) := map_zero_of_coeffPattern P φ ψ fun t ht ↦
      same t (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨W,hW,Finset.mem_biUnion.mpr ⟨P,mem,ht⟩⟩⟩)
    exact or_congr (eq _ (Finset.mem_insert_self ..)) (exists_congr fun j ↦
      not_congr (eq _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
  exact ⟨fun h ↦ dimAtMost_of_coordinate_equations _ fun a ↦
    (relation a).mp (coordinate_equation_of_dimension _ h (Nat.lt_succ_self d) a),
    fun h ↦ dimAtMost_of_coordinate_equations _ fun a ↦
    (relation a).mpr (coordinate_equation_of_dimension _ h (Nat.lt_succ_self d) a)⟩

/-- The Krull dimensions, including the value for an empty geometric
fibre, agree whenever the coefficient tests have the same zero pattern. -/
theorem chartAffineDim_reductionTests (u : Poly R n) (G : Fin s → Poly R n) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ t ∈ H, φ t = 0 ↔ ψ t = 0) →
      affineDim {x | (∀ j, eval₂ φ x (G j) = 0) ∧ eval₂ φ x u ≠ 0} =
      affineDim {x | (∀ j, eval₂ ψ x (G j) = 0) ∧ eval₂ ψ x u ≠ 0} := by
  obtain ⟨Z,points⟩ := chartSolubility_tests u G
  choose D bound using fun i : Fin (n+1) ↦ chartDimension_reductionTests u G i.val
  refine ⟨Z ∪ Finset.univ.biUnion D,?_⟩
  intro k l _ _ _ _ φ ψ same
  let S {L : Type} [Field L] (h : R →+* L) := {x | (∀ j, eval₂ h x (G j) = 0) ∧ eval₂ h x u ≠ 0}
  have existsPoint : (S φ).Nonempty ↔ (S ψ).Nonempty :=
    points k l φ ψ fun t ht ↦ same t (Finset.mem_union_left _ ht)
  have compare (i : Fin (n+1)) : dimAtMost (S φ) i.val ↔ dimAtMost (S ψ) i.val :=
    bound i k l φ ψ fun t ht ↦ same t (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩))
  change affineDim (S φ) = affineDim (S ψ)
  by_cases point : (S φ).Nonempty
  · have natural {L : Type} [Field L] [IsAlgClosed L] (V : Set (Vec L n)) (nonempty : V.Nonempty) :
        ∃ i : Fin (n+1), affineDim V = i.val := by
      have ambient := dimAtMost_of_affineDim_le V ((affineDim_mono (Set.subset_univ V)).trans_eq (affineDim_univ n))
      rcases ambient with empty | ⟨d,hd,le⟩
      · exact (nonempty.ne_empty empty).elim
      exact ⟨⟨d,by omega⟩,hd⟩
    obtain ⟨i,hi⟩ := natural _ point
    obtain ⟨j,hj⟩ := natural _ (existsPoint.mp point)
    exact le_antisymm ((affineDim_le_of_dimAtMost ((compare j).mpr (dimAtMost_of_affineDim_le _ hj.le))).trans_eq hj.symm)
      ((affineDim_le_of_dimAtMost ((compare i).mp (dimAtMost_of_affineDim_le _ hi.le))).trans_eq hi.symm)
  have left := Set.not_nonempty_iff_eq_empty.mp point
  have right := Set.not_nonempty_iff_eq_empty.mp (point ∘ existsPoint.mpr)
  have dimEmpty (L : Type) [Field L] : affineDim (∅ : Set (Vec L n)) = ⊥ := by
    rw [affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton]
  rw [left,right,dimEmpty k,dimEmpty l]

end DimensionGrowth
