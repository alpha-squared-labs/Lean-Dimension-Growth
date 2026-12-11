/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Pulling a degree cover back along the linear diagonal. Equality of the
two coordinate blocks in every output quotient preserves its Hilbert function. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

@[expose] def diagonalFold (k : Type*) [Field k] (n : ℕ) : Poly k (n+n) →ₐ[k] Poly k n :=
  rename (Fin.append id id)

private theorem eval_fold {k : Type*} [Field k] {n : ℕ} (x : Vec k n) (f : Poly k (n+n)) :
    aeval (R := k) x (diagonalFold k n f) = aeval (Fin.append x x) f := by
  rw [diagonalFold,aeval_rename]
  have eq : x ∘ Fin.append id id = Fin.append x x := by
    funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  rw [eq]

private theorem diagonal_component {k : Type*} [Field k] {n d δ : ℕ}
    (U : Ideal (Poly k (n+n))) (prime : IsProjectiveIdeal U) (degree : DimDegree U d δ)
    (diag : ∀ i : Fin n, X (i.natAdd n) - X (i.castAdd n) ∈ U) :
    ∃ p : Ideal (Poly k n), IsProjectiveIdeal p ∧ DimDegree p d δ ∧
      (∀ f ∈ U, diagonalFold k n f ∈ p) ∧
      ∀ x : Vec k n, x ∈ zeroLocus k p ↔ Fin.append x x ∈ zeroLocus k U := by
  let : U.IsPrime := prime.2.1
  let q := Ideal.Quotient.mkₐ k U
  let left := rename (R := k) (Fin.castAdd n : Fin n → Fin (n+n))
  let φ := q.comp left
  let p := RingHom.ker φ.toRingHom
  have mem (f : Poly k n) : f ∈ p ↔ left f ∈ U := Ideal.Quotient.eq_zero_iff_mem
  have coords (i : Fin n) : q (X (i.natAdd n)) = q (X (i.castAdd n)) := by
    have v : q (X (i.natAdd n) - X (i.castAdd n)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (diag i)
    rwa [map_sub,sub_eq_zero] at v
  have agree : φ.comp (diagonalFold k n) = q := by
    ext j
    cases j using Fin.addCases with
    | left i => simp [φ,left,diagonalFold]
    | right i => simpa [φ,left,diagonalFold,-Fin.natAdd_eq_addNat] using (coords i).symm
  have foldMem (g : Poly k (n+n)) (hg : g ∈ U) : diagonalFold k n g ∈ p :=
    (DFunLike.congr_fun agree g).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hg)
  have proj : IsProjectiveIdeal p := by
    refine ⟨fun f h t ↦ (mem _).mpr ?_,RingHom.ker_isPrime φ.toRingHom,?_⟩
    · change rename _ (homogeneousComponent t f) ∈ U
      rw [rename_homogeneousComponent]
      exact prime.1 _ ((mem _).mp h) t
    · obtain ⟨j,hj⟩ := prime.2.2
      cases j using Fin.addCases with
      | left i => exact ⟨i,fun h ↦ hj (by simpa [left] using (mem _).mp h)⟩
      | right i =>
        refine ⟨i,fun h ↦ hj (Ideal.Quotient.eq_zero_iff_mem.mp ((coords i).trans ?_))⟩
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa [left] using (mem _).mp h)
  have ranks (t : ℕ) : hilbertFunction p t = hilbertFunction U t := by
    let g := Ideal.kerLiftAlg φ
    let s := (homogeneousSubmodule (Fin n) k t).map (Ideal.Quotient.mkₐ k p).toLinearMap
    let u := (homogeneousSubmodule (Fin (n+n)) k t).map q.toLinearMap
    have eq : s.map g.toLinearMap = u := by
      ext z
      constructor
      · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
        exact ⟨left f,IsHomogeneous.rename_isHomogeneous (f := Fin.castAdd n) hf,rfl⟩
      · rintro ⟨f,hf,rfl⟩
        exact ⟨Ideal.Quotient.mk p (diagonalFold k n f),⟨_,IsHomogeneous.rename_isHomogeneous
          (f := Fin.append id id) hf,rfl⟩,DFunLike.congr_fun agree f⟩
    change Module.finrank k s = Module.finrank k u
    rw [← eq]
    let e : s ≃ₗ[k] s.map g.toLinearMap :=
      Submodule.equivMapOfInjective g.toLinearMap (Ideal.kerLiftAlg_injective φ) s
    exact e.finrank_eq
  have deg : DimDegree p d δ := by simpa only [DimDegree,ranks] using degree
  refine ⟨p,proj,deg,foldMem,fun x ↦ ⟨?_,?_⟩⟩
  · intro hx f hf
    rw [← eval_fold]
    exact hx _ (foldMem _ hf)
  · intro hx f hf
    have eq : aeval (Fin.append x x) (left f) = aeval (R := k) x f := by
      rw [show left f = rename (Fin.castAdd n) f from rfl, aeval_rename]
      rw [show Fin.append x x ∘ Fin.castAdd n = x from funext (Fin.append_left x x)]
    exact eq ▸ hx _ ((mem _).mp hf)

/-- Linear diagonal pullback preserves the total degree bound on reduced
components. The forms may contain entire intermediate components. -/
theorem projectiveDegreeCover.diagonal {k : Type*} [Field k] {n M : ℕ}
    {J : Ideal (Poly k (n+n))} (h : projectiveDegreeCover J M) :
    projectiveDegreeCover (J.map (diagonalFold k n)) M := by
  classical
  let D (i : Fin n) : Poly k (n+n) := X (i.natAdd n) - X (i.castAdd n)
  let forms := List.ofFn D
  let A := J ⊔ Ideal.span {F | F ∈ forms}
  have cuts : projectiveDegreeCover A M := h.linearSections forms (by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact (isHomogeneous_X k _).sub (isHomogeneous_X k _))
  obtain ⟨pieces,budget,good,cover⟩ := cuts
  have diag (t) (ht : t ∈ pieces) (i) : D i ∈ t.1 := (good t ht).1
    ((show Ideal.span {F | F ∈ forms} ≤ A from le_sup_right)
      (Ideal.subset_span (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  choose p hp degree drops points using fun t : {t // t ∈ pieces} ↦ diagonal_component t.val.1
    (good _ t.property).2.1 (good _ t.property).2.2.2 (diag _ t.property)
  let entry (t : {t // t ∈ pieces}) := (p t,t.val.2)
  have diagLocus (x : Vec k n) :
      x ∈ zeroLocus k (J.map (diagonalFold k n)) ↔ Fin.append x x ∈ zeroLocus k A := by
    have eq : ∀ z : Vec k n, ∀ H : Ideal (Poly k n),
        z ∈ zeroLocus k H ↔ H ≤ vanishingIdeal k {z} := fun z H ↦
      ⟨fun hz f hf ↦ (mem_vanishingIdeal_singleton_iff z f).mpr (hz _ hf),
       fun le f hf ↦ (mem_vanishingIdeal_singleton_iff z f).mp (le hf)⟩
    rw [eq, Ideal.map_le_iff_le_comap]
    constructor
    · intro le
      have v : A ≤ vanishingIdeal k {Fin.append x x} := sup_le (fun f hf ↦
        (mem_vanishingIdeal_singleton_iff _ f).mpr ((eval_fold x f) ▸
          ((mem_vanishingIdeal_singleton_iff x _).mp (le hf)))) (Ideal.span_le.mpr (by
          intro f hf
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
          exact (mem_vanishingIdeal_singleton_iff _ _).mpr (by simp [D,-Fin.natAdd_eq_addNat])))
      exact fun f hf ↦ (mem_vanishingIdeal_singleton_iff _ f).mp (v hf)
    · intro hx f hf
      apply (mem_vanishingIdeal_singleton_iff x _).mpr
      rw [eval_fold]
      exact hx _ ((show J ≤ A from le_sup_left) hf)
  refine ⟨pieces.attach.map entry,?_,?_,?_⟩
  · rw [List.map_map]
    change (pieces.attach.map (fun t ↦ t.val.2.2)).sum ≤ M
    rwa [List.attach_map_val (l := pieces) (f := fun t ↦ t.2.2)]
  · intro u hu
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hu
    exact ⟨Ideal.map_le_iff_le_comap.mpr (fun f hf ↦ drops t f ((good _ t.property).1
      ((show J ≤ A from le_sup_left) hf))),hp t,(good _ t.property).2.2.1,degree t⟩
  · intro x nx
    have nz : Fin.append x x ≠ 0 := fun he ↦ nx (funext fun i ↦ by simpa using congrFun he (i.castAdd n))
    rw [diagLocus,cover _ nz]
    constructor
    · rintro ⟨t,ht,xh⟩
      let u : {t // t ∈ pieces} := ⟨t,ht⟩
      exact ⟨entry u,List.mem_map.mpr ⟨u,List.mem_attach _ _,rfl⟩,(points u x).mpr xh⟩
    · rintro ⟨t,ht,xh⟩
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨u.val,u.property,(points u x).mp xh⟩

/-- For the projective intersection inequality it suffices to bound the
degree of the product of the two affine cones, in disjoint coordinates. -/
theorem intersectionCover_of_product {k : Type*} [Field k] {n M : ℕ} (P Q : Ideal (Poly k n))
    (h : projectiveDegreeCover
      (P.map (rename (Fin.castAdd n : Fin n → _)) ⊔ Q.map (rename (Fin.natAdd n : Fin n → _))) M) :
    projectiveDegreeCover (P ⊔ Q) M := by
  have left : (diagonalFold k n).comp (rename (Fin.castAdd n)) = AlgHom.id k (Poly k n) := by
    ext; simp [diagonalFold,-Fin.natAdd_eq_addNat]
  have right : (diagonalFold k n).comp (rename (Fin.natAdd n)) = AlgHom.id k (Poly k n) := by
    ext; simp [diagonalFold,-Fin.natAdd_eq_addNat]
  have out := h.diagonal
  rw [Ideal.map_sup] at out
  change projectiveDegreeCover
    ((P.map (rename _).toRingHom |>.map (diagonalFold k n).toRingHom) ⊔
      (Q.map (rename _).toRingHom |>.map (diagonalFold k n).toRingHom)) M at out
  rw [Ideal.map_map,Ideal.map_map,
    show (diagonalFold k n).toRingHom.comp (rename (R := k) (Fin.castAdd n)).toRingHom = RingHom.id _ from
      congrArg AlgHom.toRingHom left,
    show (diagonalFold k n).toRingHom.comp (rename (R := k) (Fin.natAdd n)).toRingHom = RingHom.id _ from
      congrArg AlgHom.toRingHom right,Ideal.map_id,Ideal.map_id] at out
  exact out

end DimensionGrowth
