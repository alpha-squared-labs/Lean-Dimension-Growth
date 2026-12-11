/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeCurves
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.HypersurfaceSection
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks

/-! Removing one free vertex coordinate preserves the embedded degree.
Conversely the inverse image of a scroll under the tail projection is
the scroll obtained by appending a zero-degree block. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n d δ : ℕ}

private def insertHeadPolynomial (a : k) : Poly k (n+1) →ₐ[k] Poly k n := aeval (Fin.cons (C a) X)

private theorem insertHead_eval (a : k) (x : Vec k n) (f : Poly k (n+1)) :
    eval x (insertHeadPolynomial a f)=eval (Fin.cons a x) f := by
  change aeval x (aeval (Fin.cons (C a) X) f)=_
  rw [comp_aeval_apply]
  have h : (fun i : Fin (n+1) ↦ aeval (R:=k) x ((Fin.cons (α:=fun _ ↦ Poly k n) (C a) X) i))=Fin.cons a x := by
    funext i; cases i using Fin.cases <;> simp
  rw [h,aeval_eq_eval]

/-- The graded ring of the zero-head hyperplane section of a cylinder
has exactly the Hilbert function of the base, even in small degrees. -/
theorem cylinder_headSectionHilbert (S : Set (Vec k n)) (t : ℕ) :
    hilbertFunction (vanishingIdeal k (Fin.tail ⁻¹' S) ⊔ Ideal.span {X (0:Fin (n+1))}) t
      =hilbertFunction (vanishingIdeal k S) t := by
  let I := vanishingIdeal k (Fin.tail ⁻¹' S)
  let J := I ⊔ Ideal.span {X (0:Fin (n+1))}
  let A := vanishingIdeal k S
  let q := Ideal.Quotient.mkₐ k J
  let b := Ideal.Quotient.mkₐ k A
  let h := insertHeadPolynomial (n:=n) (0:k)
  let p := rename (R:=k) (Fin.succ : Fin n → Fin (n+1))
  have subst : h.comp p=AlgHom.id k _ := by ext; simp [h,p,insertHeadPolynomial]
  have head : q (X 0)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    ((show Ideal.span {X (0:Fin (n+1))}≤J from le_sup_right) (Ideal.mem_span_singleton_self _))
  have recover : (q.comp p).comp h=q := by
    ext i : 1
    cases i using Fin.cases <;> simp [h,p,insertHeadPolynomial,head]
  let φ := b.comp h
  have ker : RingHom.ker φ.toRingHom=J := by
    apply le_antisymm
    · intro f van
      have mem : h f∈A := Ideal.Quotient.eq_zero_iff_mem.mp van
      have tail : p (h f)∈I := by
        intro x hx
        change eval x (rename Fin.succ (h f))=0
        rw [eval_rename]; exact mem (Fin.tail x) hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q f=0
      rw [←recover]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show I≤J from le_sup_left) tail)
    · apply sup_le
      · intro f hf
        change b (h f)=0
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        intro x hx
        change eval x (insertHeadPolynomial 0 f)=0
        rw [insertHead_eval]
        exact hf _ (by simpa [Fin.tail] using hx)
      · apply (Ideal.span_singleton_le_iff_mem _).mpr
        change b (h (X 0))=0
        simp [h,insertHeadPolynomial]
  change hilbertFunction J t=_
  rw [←ker,hilbertFunction_ker_map_eq]
  apply congrArg (fun V : Submodule k (Poly k n ⧸ A) ↦ finrank k V)
  change (homogeneousSubmodule (Fin (n+1)) k t).map φ.toLinearMap=(homogeneousSubmodule (Fin n) k t).map b.toLinearMap
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    refine ⟨h g,?_,rfl⟩
    have lin (i : Fin (n+1)) : ((Fin.cons (α:=fun _ ↦ Poly k n) (C (0:k)) X) i).IsHomogeneous 1 := by
      cases i using Fin.cases <;> simp [isHomogeneous_X,isHomogeneous_zero]
    change ((aeval (R:=k) (Fin.cons (α:=fun _ ↦ Poly k n) (C 0) X)) g).IsHomogeneous t
    simpa only [one_mul,mul_one] using (show g.IsHomogeneous t from hg).aeval _ lin
  · rintro _ ⟨g,hg,rfl⟩
    refine ⟨p g,(show g.IsHomogeneous t from hg).rename_isHomogeneous,?_⟩
    exact congrArg b (DFunLike.congr_fun subst g)

/-- Cutting the affine cone by a hyperplane complementary to its free
axis reduces projective dimension by one and preserves degree. -/
theorem cylinder_baseDimDegree (S : Set (Vec k n)) (point : S.Nonempty)
    (pi : IsProjectiveIdeal (vanishingIdeal k (Fin.tail ⁻¹' S)))
    (degree : coneDegree (Fin.tail ⁻¹' S) (d+1) δ) : coneDegree S d δ := by
  obtain ⟨x,hx⟩ := point
  have proper : X (0:Fin (n+1))∉vanishingIdeal k (Fin.tail ⁻¹' S) := by
    intro h
    have v := h (Fin.cons (α:=fun _ : Fin (n+1) ↦ k) 1 x) (by simpa [Fin.tail] using hx)
    simp at v
  obtain ⟨P,nz,dim,lc,T,test⟩ := section_dimDegree _ pi degree (isHomogeneous_X k (0:Fin (n+1))) proper (by decide)
  refine ⟨P,nz,dim,by simpa using lc,T,fun t ht ↦ ?_⟩
  exact (test t ht).trans (congrArg (Nat.cast : ℕ → ℚ) (cylinder_headSectionHilbert S t))

private theorem cylinder_closure (S : Set (Vec k n)) :
    zeroLocus k (vanishingIdeal k (Fin.tail ⁻¹' S))=Fin.tail ⁻¹' zeroLocus k (vanishingIdeal k S) := by
  ext x
  constructor
  · intro member f hf
    have vanish : rename Fin.succ f∈vanishingIdeal k (Fin.tail ⁻¹' S) := by
      intro y hy
      change eval y (rename Fin.succ f)=0
      rw [eval_rename]; exact hf _ hy
    have eq := member _ vanish
    change eval x (rename Fin.succ f)=0 at eq
    rw [eval_rename] at eq; exact eq
  · intro member f hf
    have vanish : insertHeadPolynomial (x 0) f∈vanishingIdeal k S := by
      intro y hy
      change eval y (insertHeadPolynomial (x 0) f)=0
      rw [insertHead_eval]
      exact hf _ (by simpa [Fin.tail] using hy)
    have eq := member _ vanish
    change eval (Fin.tail x) (insertHeadPolynomial (x 0) f)=0 at eq
    change eval x f=0
    simpa only [insertHead_eval,Fin.cons_self_tail] using eq

/-- Adding a free coordinate to an arbitrary scroll amounts to adding a
zero block; the equality also holds on the closure at both base charts. -/
theorem scroll_cylinder {S : Set (Vec k n)} (model : scroll S) : scroll (Fin.tail ⁻¹' S) := by
  classical
  obtain ⟨r,a,L,repr⟩ := model
  let a' : Fin (r+1) → ℕ := Fin.cons 0 a
  let H := (LinearEquiv.piUnique k (fun _ : Fin 1 ↦ k)).symm
  let E : Vec k (n+1) ≃ₗ[k] ((i : Fin (r+1)) → Fin (a' i+1) → k) :=
    (Fin.consLinearEquiv k (fun _ : Fin (n+1) ↦ k)).symm.trans
      ((H.prodCongr L).trans (Fin.consLinearEquiv k (fun i ↦ Fin (a' i+1) → k)))
  have param : scrollParameters a' E=Fin.tail ⁻¹' scrollParameters a L := by
    ext x
    constructor
    · rintro ⟨s,t,u,coords⟩
      exact ⟨s,t,Fin.tail u,fun i j ↦ coords i.succ j⟩
    · rintro ⟨s,t,u,coords⟩
      refine ⟨s,t,Fin.cons (x 0) u,?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        intro j
        have h : j=0 := Fin.ext (by change j.val=0; have : j.val<1 := j.isLt; omega)
        subst j
        change x 0=x 0*s^(0-0:ℕ)*t^0
        simp
      | succ i => exact coords i
  refine ⟨r+1,a',E,?_⟩
  change Fin.tail ⁻¹' S=zeroLocus k (vanishingIdeal k (scrollParameters a' E))
  rw [param,cylinder_closure,repr]; rfl

end DimensionGrowth
