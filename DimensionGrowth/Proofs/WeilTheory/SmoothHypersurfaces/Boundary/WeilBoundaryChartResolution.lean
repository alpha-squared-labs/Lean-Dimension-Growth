/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryFaces

/-! Applying the Euclidean substitutions to the full hypersurface
equations and taking the scheme-theoretic closure of the torus part
produces smooth charts in both models at infinity. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.WeilDeformation

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- The ideal of the closure of a plane hypersurface restricted to the
coordinate torus. -/
abbrev torusClosureIdeal (f : Poly A 2) : Ideal (Poly A 2) :=
  let J := Ideal.span {f}
  let π := Ideal.Quotient.mk J
  RingHom.ker ((algebraMap _ (Localization.Away (π (X 0*X 1)))).comp π)

/-- A finite family of coordinate blowups after which every chart of the
strict transform and all its coordinate boundary intersections are smooth. -/
inductive SmoothAfterBoundaryBlowups (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :
    Poly A 2 → Prop where
  | terminal (f : Poly A 2) (smooth : smoothBoundaryFaces R (torusClosureIdeal f)) :
      SmoothAfterBoundaryBlowups R A f
  | blowup (f : Poly A 2)
      (first : SmoothAfterBoundaryBlowups R A (boundaryBlowupFirst A f))
      (second : SmoothAfterBoundaryBlowups R A (boundaryBlowupSecond A f)) :
      SmoothAfterBoundaryBlowups R A f

private abbrev planeMonomial (f : Poly A 2) := ∃ r s : ℕ, f = X 0^r*X 1^s

private theorem firstMonomial {f : Poly A 2} (h : planeMonomial f) : planeMonomial (boundaryBlowupFirst A f) := by
  obtain ⟨r,s,rfl⟩ := h
  exact ⟨r+s,s,by simp [boundaryBlowupFirst,mul_pow,pow_add,mul_assoc]⟩

private theorem secondMonomial {f : Poly A 2} (h : planeMonomial f) : planeMonomial (boundaryBlowupSecond A f) := by
  obtain ⟨r,s,rfl⟩ := h
  exact ⟨r,r+s,by simp [boundaryBlowupSecond,mul_pow,pow_add,mul_assoc]⟩

abbrev regularBoundaryFaces (R : Type) [CommRing R] [Algebra R A] (f : Poly A 2) :=
  (∀ i, ¬ X i ∣ f) ∧ smoothBoundaryFaces R (Ideal.span {f})

private theorem smoothFromPrincipalization [IsDomain A] (t : A)
    (good : ∀ (a b : ℕ), a.Coprime b →
      let M : Poly A 2 := X 0^a*X 1^b
      regularBoundaryFaces R (C t*M-1) ∧ regularBoundaryFaces R (C t-M))
    {f h : Poly A 2} (sub : PrincipalAfterBoundaryBlowups A 1 f h) (mf : planeMonomial f) (mh : planeMonomial h) :
    SmoothAfterBoundaryBlowups R A (C t*h-f) := by
  induction sub with
  | first c a b cop =>
    obtain ⟨r,s,rfl⟩ := mf
    let m : Poly A 2 := X 0^r*X 1^s
    let g : Poly A 2 := C t*(X 0^a*X 1^b)-1
    have hg := (good a b cop).1
    apply SmoothAfterBoundaryBlowups.terminal
    rw [show C t*(m*X 0^a*X 1^b)-m = m*g by dsimp [g]; ring]
    rw [show torusClosureIdeal (m*g) = _ from removeBoundaryMonomial g r s (hg.1 0) (hg.1 1)]
    exact hg.2
  | second c a b cop =>
    obtain ⟨r,s,rfl⟩ := mh
    let m : Poly A 2 := X 0^r*X 1^s
    let g : Poly A 2 := C t-(X 0^a*X 1^b)
    have hg := (good a b cop).2
    apply SmoothAfterBoundaryBlowups.terminal
    rw [show C t*m-m*X 0^a*X 1^b = m*g by dsimp [g]; ring]
    rw [show torusClosureIdeal (m*g) = _ from removeBoundaryMonomial g r s (hg.1 0) (hg.1 1)]
    exact hg.2
  | blowup _ _ left right =>
    apply SmoothAfterBoundaryBlowups.blowup
    · simpa only [map_sub,map_mul,show boundaryBlowupFirst A (C t) = C t by simp [boundaryBlowupFirst]] using
        left (firstMonomial mf) (firstMonomial mh)
    · simpa only [map_sub,map_mul,show boundaryBlowupSecond A (C t) = C t by simp [boundaryBlowupSecond]] using
        right (secondMonomial mf) (secondMonomial mh)

private theorem smoothAfterPowers [IsDomain A] (t : A) (d q : ℕ) (cop : d.Coprime q)
    (good : ∀ (a b : ℕ), a.Coprime b →
      let M : Poly A 2 := X 0^a*X 1^b
      regularBoundaryFaces R (C t*M-1) ∧ regularBoundaryFaces R (C t-M)) :
    SmoothAfterBoundaryBlowups R A (C t*X 1^q-X 0^d) := by
  have p := principalizeBoundaryPowers (R := A) d q
  rw [show d.gcd q = 1 from cop] at p
  exact smoothFromPrincipalization t good p ⟨d,0,by simp⟩ ⟨0,q,by simp⟩

theorem transverseTerminalData (R : Type) [CommRing R] [IsDomain R] (a b : ℕ) :
    let M : Poly (Polynomial R) 2 := X 0^a*X 1^b
    regularBoundaryFaces R (C Polynomial.X*M-1) ∧ regularBoundaryFaces R (C Polynomial.X-M) := by
  have reg := transverseBoundaryNoVerticalFactors (R := R) a b
  have sm := transverseBoundaryFaces R a b
  exact ⟨⟨fun i ↦ (reg i).2,sm.2⟩,⟨fun i ↦ (reg i).1,sm.1⟩⟩

theorem unitTerminalData (k R : Type) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (a b : ℕ) (ab : a.Coprime b) :
    let M : Poly R 2 := X 0^a*X 1^b
    regularBoundaryFaces R (M-1) ∧ regularBoundaryFaces R (1-M) := by
  intro M
  have val : eval (0 : Vec R 2) (M-1) = -1 := (primitiveBoundaryAxes a b ab).2.2
  have nd (i : Fin 2) : ¬ X i ∣ M-1 := by
    rintro ⟨v,e⟩
    rw [e] at val
    simp at val
  have sm := primitiveBoundaryFaces k R a b ab
  refine ⟨⟨nd,sm⟩,?_⟩
  change (∀ i : Fin 2, ¬ X i ∣ 1-M) ∧ smoothBoundaryFaces R (Ideal.span {1-M})
  rw [← neg_sub M 1,Ideal.span_singleton_neg]
  exact ⟨fun i h ↦ nd i (dvd_neg.mp h),sm⟩

/-- For the transverse numerator the coordinate model is
`t w^q = z^d`. Its terminal strict transforms and coordinate faces are smooth. -/
theorem resolveTransversePhase (R : Type) [CommRing R] [IsDomain R] (d q : ℕ) (cop : d.Coprime q) :
    SmoothAfterBoundaryBlowups R (Polynomial R) (C Polynomial.X*X 1^q-X 0^d) :=
  smoothAfterPowers Polynomial.X d q cop (fun a b _ ↦ transverseTerminalData R a b)

/-- For a unit numerator the étale coordinate model is `w^q = z^d`.
The saturated equations and all their coordinate faces are smooth
relative to any integral coefficient algebra of the ground field. -/
theorem resolveUnitPhase (k R : Type) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    (d q : ℕ) (cop : d.Coprime q) : SmoothAfterBoundaryBlowups R R (X 1^q-X 0^d) := by
  have h := smoothAfterPowers (R := R) (A := R) 1 d q cop
  simp only [map_one,one_mul] at h
  exact h (unitTerminalData k R)

end DimensionGrowth.WeilDeformation
