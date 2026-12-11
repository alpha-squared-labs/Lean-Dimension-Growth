/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.SmoothPlaneHilbertClass
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.SmoothPlaneHilbertBudget
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.LowMultiplicityPlanePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicPrimeCount
import Mathlib.Tactic

/-! The total cost of the smooth residue classes of a plane curve at
one prime of suitable norm. Even a nonreduced special fibre contributes
at most twice its degree times the residue field size many classes. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical
namespace DimensionGrowth

/-- Assemble smooth residue classes on any subset of the height ball.
One proper degree-r section for each occupied class costs at most 2δq sections. -/
theorem smoothPlane_primeEquationsOn {K : Type} [Field K] [NumberField K] {δ r : ℕ}
    {F : Poly K 3} {A B : ℝ} (model : PlaneCurveIntegralFrame F δ A)
    (hom : F.IsHomogeneous δ) (P : Ideal (𝓞 K)) (maximal : P.IsMaximal) (np : P≠⊥) (content : A<P.absNorm)
    (X : Set (Point K 3)) (low : X⊆model.lowPoints B P maximal 2)
    (localCut : letI := maximal; letI := Ideal.Quotient.field P
      ∀ (b : Point (𝓞 K ⧸ P) 3), (∃ j, eval b.rep (pderiv j (MvPolynomial.map (Ideal.Quotient.mk P) model.equation))≠0) →
        ∀ (T : Finset (Point K 3)), (∀ p∈T, p∈X) →
          (∀ p∈T, ∃ a : 𝓞 K ⧸ P, a≠0 ∧ Ideal.Quotient.mk P ∘ model.x p=a • b.rep) →
          ∃ H : Poly K 3, H.IsHomogeneous r ∧ ¬F∣H ∧ ∀ p∈T, p∈hypersurface H) :
    ∃ cuts : Finset (Poly K 3), cuts.card≤2*δ*P.absNorm ∧
      (∀ H∈cuts, H.IsHomogeneous r ∧ ¬F∣H) ∧
      ∀ p∈X, ∃ H∈cuts, p∈hypersurface H := by
  let _ := maximal
  let k := 𝓞 K ⧸ P
  let _ : Field k := Ideal.Quotient.field P
  let _ : Finite k := Ring.HasFiniteQuotients.finiteQuotient np
  let _ : Fintype k := Fintype.ofFinite k
  let red := Ideal.Quotient.mk P
  let f := MvPolynomial.map red model.equation
  have fh : f.IsHomogeneous δ := model.homogeneous.map red
  let proj (p : Point K 3) : Point k 3 := Projectivization.mk k (red ∘ model.x p) (model.pointReduction P content p)
  have finite : X.Finite := (atHeight_finite (hypersurface F) B).subset (fun _ h ↦ (low h).1)
  let classes := finite.toFinset.image proj
  let fibre (b : Point k 3) := finite.toFinset.filter (fun p ↦ proj p=b)
  have scale (p) (b : Point k 3) (eq : proj p=b) : ∃ a : k, a≠0 ∧ red ∘ model.x p=a • b.rep := by
    obtain ⟨a,h⟩ := (Projectivization.mk_eq_mk_iff k _ _ (model.pointReduction P content p) b.rep_ne_zero).mp
      (eq.trans b.mk_rep.symm)
    exact ⟨a,a.ne_zero,h.symm⟩
  have hits (b) (h : b∈classes) : b∈hypersurface f := by
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp h
    obtain ⟨a,na,same⟩ := scale p b eq
    have on := model.point_on hom p (low (finite.mem_toFinset.mp hp)).1.1
    have z := MvPolynomial.map_eval red (model.x p) model.equation
    rw [on,map_zero,same,fh.eval_smul] at z
    exact (mul_eq_zero.mp z.symm).resolve_left (pow_ne_zero _ na)
  have cut (b : classes) : ∃ H : Poly K 3, H.IsHomogeneous r ∧ ¬F∣H ∧
      ∀ p∈fibre b, p∈hypersurface H := by
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp b.property
    obtain ⟨a,na,same⟩ := scale x b eq
    have smooth : ∃ j, eval b.val.rep (pderiv j f)≠0 := by
      by_contra! none
      apply (low (finite.mem_toFinset.mp hx)).2
      change pointOrderAtLeast f (red ∘ model.x x) 2
      rw [same,pointOrderAtLeast_smul_iff f fh _ a na,pointOrder_two_iff_singular]
      exact ⟨hits _ b.property,none⟩
    exact localCut b.val smooth (fibre b)
      (fun p hp ↦ finite.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ scale p b (Finset.mem_filter.mp hp).2)
  choose eqs forms proper covers using cut
  let cuts := Finset.univ.image eqs
  have num := finitePlaneCurve_card f fh (model.equationReduction P content) classes hits
  have q : Fintype.card k=P.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  rw [q] at num
  refine ⟨cuts,Finset.card_image_le.trans (by simpa only [Finset.card_univ,Fintype.card_coe] using num),?_,?_⟩
  · rintro H h
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨forms b,proper b⟩
  · intro p hp
    have inside := finite.mem_toFinset.mpr hp
    let b : classes := ⟨proj p,Finset.mem_image_of_mem proj inside⟩
    exact ⟨eqs b,Finset.mem_image_of_mem eqs (Finset.mem_univ _),covers b p (Finset.mem_filter.mpr ⟨inside,rfl⟩)⟩

/-- All smooth reductions of the original projective height ball are
covered at one prime under the homogeneous Hilbert-rank budget. -/
theorem smoothPlane_primeEquations {K : Type} [Field K] [NumberField K] {δ t : ℕ}
    {F : Poly K 3} {A B : ℝ} (model : PlaneCurveIntegralFrame F δ A)
    (hom : F.IsHomogeneous δ) (irr : Irreducible F) (dTwo : 2≤δ) (large : δ≤t)
    (aOne : 1≤A) (bOne : 1≤B) (P : Ideal (𝓞 K)) (maximal : P.IsMaximal) (np : P≠⊥) (content : A<P.absNorm)
    (budget : let s := (t+2).choose 2-(t-δ+2).choose 2
      (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<(P.absNorm:ℝ)^(s.choose 2)) :
    ∃ cuts : Finset (Poly K 3), cuts.card≤2*δ*P.absNorm ∧
      (∀ H∈cuts, H.IsHomogeneous (t+1) ∧ ¬F∣H) ∧
      ∀ p∈model.lowPoints B P maximal 2, ∃ H∈cuts, p∈hypersurface H := by
  letI := maximal
  letI := Ideal.Quotient.field P
  apply smoothPlane_primeEquationsOn model hom P maximal np content _ (fun _ h ↦ h)
  intro b smooth T inside repr
  exact smoothPlane_hilbertClassEquation model hom irr dTwo large aOne bOne (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]) b.rep b.rep_ne_zero smooth T
    (fun p hp ↦ (inside p hp).1) repr (by rwa [Ideal.mk_ker])

end DimensionGrowth
