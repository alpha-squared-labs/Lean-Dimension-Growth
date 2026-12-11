/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ChartProjection
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import Mathlib.Algebra.MvPolynomial.Funext

/-! Eliminants over the image of a polynomial map for the fibre-dimension
inequality. Their leading coefficients are allowed to vary between strata. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- On every point of a chart one of a finite list of equations for the
selected coordinates vanishes without specializing to the zero polynomial.
The list is over the polynomial ring of the image coordinates. -/
private theorem chart_fibre_relations {k : Type} [Field k] [IsAlgClosed k] {n m s : ℕ}
    (U : Chart k n) (f : Fin m → Poly k n) (a : Fin s → Fin n)
    (fib : ∀ y : Vec k m, ∃ L : Poly k s, L ≠ 0 ∧ ∀ x ∈ U.carrier,
      (∀ i, eval x (f i) = y i) → eval (x ∘ a) L = 0) :
    ∃ T : Finset (Poly (Poly k m) s), ∀ x ∈ U.carrier,
      let y := fun i ↦ eval x (f i)
      ∃ g ∈ T, map (eval y) g ≠ 0 ∧ eval₂ (eval y) (x ∘ a) g = 0 := by
  classical
  let Y := Poly (Poly k m) s
  let l : k →+* Y := C.comp C
  let eqs : Fin (U.equations.length+(m+s)) → Poly Y n := Fin.addCases
    (fun i ↦ map l (U.equations.get i)) (Fin.addCases
      (fun i ↦ map l (f i) - C (C (X i))) (fun i ↦ X (a i) - C (X i)))
  obtain ⟨V,hV⟩ := chart_elimination_over_parameters (map l U.inequations.prod) eqs
  let sol (y : Vec k m) (z : Vec k s) := eval₂Hom (eval y) z
  have sdef (y : Vec k m) (z : Vec k s) :
      (∃ x ∈ U.carrier, (∀ i, eval x (f i) = y i) ∧ x ∘ a = z) ↔
      ∃ W ∈ V, (∀ j, sol y z (W.g j) = 0) ∧ sol y z W.f ≠ 0 := by
    rw [← hV k (sol y z)]
    apply exists_congr
    intro x
    have hcomp : (sol y z).comp l = RingHom.id k := by
      apply RingHom.ext
      intro t
      simp [sol, l]
    have ev (g : Poly k n) : eval₂ (sol y z) x (map l g) = eval x g := by
      rw [eval₂_map, hcomp, eval₂_id]
    have ef (i : Fin m) : eval₂ (sol y z) x (map l (f i) - C (C (X i))) = eval x (f i) - y i := by
      change eval₂Hom (sol y z) x _ = _
      rw [map_sub, eval₂Hom_C, show eval₂Hom (sol y z) x (map l (f i)) = _ from ev _]
      simp [sol]
    have ex (i : Fin s) : eval₂ (sol y z) x (X (a i) - C (X i)) = x (a i) - z i := by
      change eval₂Hom (sol y z) x _ = _
      simp [sol]
    simp only [eqs, Fin.forall_fin_add, Fin.addCases_left, Fin.addCases_right, ef, ex, ev, sub_eq_zero]
    have hn : eval x U.inequations.prod ≠ 0 ↔ ∀ p ∈ U.inequations, eval x p ≠ 0 := by
      rw [map_list_prod, ne_eq, List.prod_eq_zero_iff]
      simp
    rw [hn]
    change ((_ ∧ _) ∧ _ ∧ _) ↔ _
    rw [funext_iff]
    have hall : (∀ i, eval x (U.equations.get i) = 0) ↔ ∀ p ∈ U.equations, eval x p = 0 :=
      ⟨fun h p hp ↦ (List.mem_iff_get.mp hp).elim fun i hi ↦ hi ▸ h i,
        fun h i ↦ h _ (U.equations.get_mem i)⟩
    rw [hall]
    tauto
  refine ⟨V.biUnion (fun W ↦ Finset.univ.image W.g), ?_⟩
  intro x hx
  let y := fun i ↦ eval x (f i)
  obtain ⟨W,hW,hg,hopen⟩ := (sdef y (x ∘ a)).mp ⟨x,hx,fun _ ↦ rfl,rfl⟩
  have ev (z : Vec k s) (P : Y) : eval z (map (eval y) P) = sol y z P := eval_map ..
  have hn : map (eval y) W.f ≠ 0 := fun h ↦ hopen (by rw [← ev, h, map_zero])
  obtain ⟨L,hL,hvan⟩ := fib y
  have neq : ∃ j, map (eval y) (W.g j) ≠ 0 := by
    by_contra! all
    apply mul_ne_zero hL hn
    apply MvPolynomial.funext
    intro z
    simp only [map_mul, map_zero]
    by_cases h : sol y z W.f = 0
    · rw [ev, h, mul_zero]
    obtain ⟨v,hv,hf,he⟩ := (sdef y z).mpr ⟨W,hW,fun j ↦ by rw [← ev, all, map_zero],h⟩
    rw [← he, hvan v hv hf, zero_mul]
  obtain ⟨j, hj⟩ := neq
  exact ⟨W.g j, Finset.mem_biUnion.mpr ⟨W,hW,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
    hj, hg j⟩

/-- A finite union of constructible charts admits one finite list for
each coordinate projection of the fibres. -/
theorem constructible_fibre_relations {k : Type} [Field k] [IsAlgClosed k] {n m s e : ℕ}
    (S : Set (Vec k n)) (cs : ∃ b, complexity S b) (f : Fin m → Poly k n) (a : Fin s → Fin n)
    (he : e < s) (fib : ∀ y : Vec k m,
      dimAtMost {x | x ∈ S ∧ ∀ i, eval x (f i) = y i} e) :
    ∃ T : Finset (Poly (Poly k m) s), ∀ x ∈ S, let y := fun i ↦ eval x (f i)
      ∃ g ∈ T, map (eval y) g ≠ 0 ∧ eval₂ (eval y) (x ∘ a) g = 0 := by
  classical
  obtain ⟨_,_,V,-,-,hV⟩ := cs
  have single (i : Fin V.length) := chart_fibre_relations (V.get i) f a (fun y ↦ by
    obtain ⟨L,hL,h⟩ := coordinate_equation_of_dimension _ (fib y) he a
    exact ⟨L,hL,fun x hx hf ↦ h x ⟨hV ▸ ⟨_,V.get_mem i,hx⟩,hf⟩⟩)
  choose T hT using single
  refine ⟨Finset.univ.biUnion T, ?_⟩
  intro x hx
  obtain ⟨U,hU,hu⟩ := hV ▸ hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hU
  obtain ⟨g,hg,hn,hz⟩ := hT i x hu
  exact ⟨g,Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hg⟩,hn,hz⟩

/-- A minimal prime over the vanishing ideal of a finite union is minimal
over the vanishing ideal of at least one piece, even for nonclosed pieces. -/
private theorem minimalPrime_piece {k : Type} [Field k] {n : ℕ} {S : Set (Vec k n)}
    {P : Ideal (Poly k n)} (hP : P ∈ (vanishingIdeal k S).minimalPrimes)
    {ι : Type} [Fintype ι] (U : ι → Set (Vec k n)) (sub : ∀ i, U i ⊆ S)
    (cover : ∀ x ∈ S, ∃ i, x ∈ U i) : ∃ i, P ∈ (vanishingIdeal k (U i)).minimalPrimes := by
  classical
  have exists_le : ∃ i, vanishingIdeal k (U i) ≤ P := by
    by_contra! h
    choose g hg hn using fun i ↦ not_le_iff_exists_mem_notMem.mp (h i)
    have hall : ∏ i, g i ∈ vanishingIdeal k S := by
      intro x hx
      obtain ⟨i,hi⟩ := cover x hx
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hg i x hi)
    obtain ⟨i,-,hi⟩ := hP.isPrime.prod_mem_iff.mp (hP.le hall)
    exact hn i hi
  obtain ⟨i,hi⟩ := exists_le
  exact ⟨i,⟨⟨hP.isPrime,hi⟩,fun Q hQ hQP ↦
    hP.2 ⟨hQ.1, (vanishingIdeal_anti_mono (sub i)).trans hQ.2⟩ hQP⟩⟩

/-- A relation with a nonzero coefficient survives at the generic point
of each component. The coefficients belong to the image coordinate algebra. -/
theorem generic_fibre_relation {k : Type} [Field k] {n m s : ℕ} (S : Set (Vec k n))
    (P : Ideal (Poly k n)) (hP : P ∈ (vanishingIdeal k S).minimalPrimes)
    (f : Fin m → Poly k n) (a : Fin s → Fin n) (T : Finset (Poly (Poly k m) s))
    (hT : ∀ x ∈ S, let y := fun i ↦ eval x (f i)
      ∃ g ∈ T, map (eval y) g ≠ 0 ∧ eval₂ (eval y) (x ∘ a) g = 0) :
    let q := Ideal.Quotient.mkₐ k P
    let b := q.comp (aeval f)
    ¬AlgebraicIndependent b.range (fun i ↦ q (X (a i))) := by
  classical
  let q := Ideal.Quotient.mkₐ k P
  let b := q.comp (aeval f)
  let pull : Poly (Poly k m) s →+* Poly k n := eval₂Hom (aeval (R := k) f).toRingHom (X ∘ a)
  let ι := (g : T) × ↥g.val.support
  let U (j : ι) := {x ∈ S | eval x (pull j.1.val) = 0 ∧
    eval x (aeval f (j.1.val.coeff j.2.val)) ≠ 0}
  have ev (x : Vec k n) : (eval x).comp (aeval f).toRingHom = eval (fun i ↦ eval x (f i)) := by
    ext <;> simp
  have evpull (x : Vec k n) (g : Poly (Poly k m) s) : eval x (pull g) =
      eval₂ (eval (fun i ↦ eval x (f i))) (x ∘ a) g := by
    change eval x ((eval₂Hom _ _) g) = _
    rw [map_eval₂Hom, ev]
    simp [Function.comp_def]
  have cover (x : Vec k n) (hx : x ∈ S) : ∃ i, x ∈ U i := by
    obtain ⟨g,hg,hn,hz⟩ := hT x hx
    obtain ⟨d,hd⟩ := exists_coeff_ne_zero hn
    rw [coeff_map] at hd
    have hmem : d ∈ g.support := mem_support_iff.mpr fun h ↦ hd (h ▸ map_zero _)
    refine ⟨⟨⟨g,hg⟩,⟨d,hmem⟩⟩,hx,(evpull x g).trans hz,?_⟩
    exact fun h ↦ hd ((RingHom.congr_fun (ev x) _).symm.trans h)
  obtain ⟨i,hi⟩ := minimalPrime_piece hP U (fun _ _ hx ↦ hx.1) cover
  let g := i.1.val
  let d := i.2.val
  have hvan : pull g ∈ vanishingIdeal k (U i) := fun _ hx ↦ hx.2.1
  have hcoeff : aeval f (g.coeff d) ∉ P := by
    intro h
    obtain ⟨w,hw,hm⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hi h
    apply hw
    intro x hx
    have hw' := hm x hx
    rw [map_mul] at hw'
    exact (mul_eq_zero.mp hw').resolve_left hx.2.2
  let F := map b.rangeRestrict.toRingHom g
  have hF : F ≠ 0 := by
    intro h
    apply hcoeff
    apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
    have hzero : F.coeff d = 0 := by simp [h]
    simp only [F, coeff_map] at hzero
    exact congrArg Subtype.val hzero
  change ¬AlgebraicIndependent b.range (fun i ↦ q (X (a i)))
  intro independent
  apply hF
  apply (algebraicIndependent_iff.mp independent)
  have comp : (algebraMap b.range (Poly k n ⧸ P)).comp b.rangeRestrict.toRingHom = b.toRingHom := rfl
  rw [aeval_def, eval₂_map, comp]
  have he := Ideal.Quotient.eq_zero_iff_mem.mpr (hi.le hvan)
  change q.toRingHom (eval₂Hom _ _ g) = 0 at he
  rw [map_eval₂Hom] at he
  exact he

end DimensionGrowth
