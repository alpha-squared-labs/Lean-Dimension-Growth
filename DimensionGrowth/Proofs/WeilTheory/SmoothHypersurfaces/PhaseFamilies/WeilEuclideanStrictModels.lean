/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilEuclideanPlaneAtlas
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryChartResolution

/-! On the genuine charts of the global modified plane the torus
closures of the unit and transverse phase equations have smooth boundary
intersections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation

variable {A : Type} [CommRing A]
private abbrev monomialPair (a b : ℕ) : Poly A 2 := X 0^a*X 1^b
private abbrev isPowerProduct (P : Poly A 2) := ∃ i j : ℕ, P = monomialPair i j

private theorem powerProduct_mul {f g : Poly A 2} (hf : isPowerProduct f) (hg : isPowerProduct g) :
    isPowerProduct (f*g) := by
  obtain ⟨a,b,rfl⟩ := hf
  obtain ⟨c,d,rfl⟩ := hg
  exact ⟨a+c,b+d,by simp only [monomialPair,pow_add]; ring⟩

private theorem powerProduct_pow {f : Poly A 2} (hf : isPowerProduct f) (n : ℕ) : isPowerProduct (f^n) := by
  obtain ⟨a,b,rfl⟩ := hf
  exact ⟨a*n,b*n,by simp only [monomialPair,mul_pow,pow_mul]⟩

private theorem pathCoordinates {d q : ℕ} {v : Poly A 2 →ₐ[A] Poly A 2} (path : EuclideanPath A d q v) :
    isPowerProduct (v (X 0)) ∧ isPowerProduct (v (X 1)) := by
  have zero : isPowerProduct (X 0 : Poly A 2) := ⟨1,0,by simp [monomialPair]⟩
  have one : isPowerProduct (X 1 : Poly A 2) := ⟨0,1,by simp [monomialPair]⟩
  induction path with
  | terminal => exact ⟨zero,one⟩
  | leftLeaf => simpa [boundaryBlowupFirst] using And.intro zero (powerProduct_mul zero one)
  | rightLeaf => simpa [boundaryBlowupSecond] using And.intro (powerProduct_mul zero one) one
  | leftChild _ _ _ _ ih =>
    simpa [boundaryBlowupFirst] using And.intro ih.1 (powerProduct_mul ih.1 ih.2)
  | rightChild _ _ _ _ ih =>
    simpa [boundaryBlowupSecond] using And.intro (powerProduct_mul ih.1 ih.2) ih.2

private def terminalPair (g : ℕ) (f h : Poly A 2) : Prop :=
  ∃ i j a b : ℕ, a.gcd b = g ∧
    ((f = monomialPair i j ∧ h = monomialPair i j * monomialPair a b) ∨
     (h = monomialPair i j ∧ f = monomialPair i j * monomialPair a b))

private theorem terminalPair_mul {g : ℕ} {f h c : Poly A 2} (sub : terminalPair g f h) (hc : isPowerProduct c) :
    terminalPair g (c*f) (c*h) := by
  obtain ⟨i,j,a,b,gcd,H⟩ := sub
  obtain ⟨k,l,eq⟩ := powerProduct_mul hc (show isPowerProduct (monomialPair (A := A) i j) from ⟨i,j,rfl⟩)
  refine ⟨k,l,a,b,gcd,?_⟩
  rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨eq,by rw [← eq]; simp only [monomialPair,mul_assoc]⟩
  · exact Or.inr ⟨eq,by rw [← eq]; simp only [monomialPair,mul_assoc]⟩

private theorem pathTerminal {d q : ℕ} {v : Poly A 2 →ₐ[A] Poly A 2} (path : EuclideanPath A d q v) :
    terminalPair (d.gcd q) (v ((X 0)^d)) (v ((X 1)^q)) := by
  induction path with
  | terminal d q stop =>
    rcases stop with rfl | rfl
    · exact ⟨0,0,0,q,rfl,Or.inl ⟨by simp [monomialPair],by simp [monomialPair]⟩⟩
    · exact ⟨0,0,d,0,rfl,Or.inr ⟨by simp [monomialPair],by simp [monomialPair]⟩⟩
  | leftLeaf d q le =>
    refine ⟨d,0,q-d,q,Nat.gcd_self_sub_left le,Or.inl ⟨by simp [boundaryBlowupFirst,monomialPair],?_⟩⟩
    simp only [boundaryBlowupFirst,map_pow,aeval_X,Matrix.cons_val_one,Matrix.cons_val_zero,mul_pow,monomialPair,pow_zero,mul_one,← mul_assoc,← pow_add,Nat.add_sub_of_le le]
  | rightLeaf d q le =>
    refine ⟨0,q,d,d-q,Nat.gcd_self_sub_right le,Or.inr ⟨by simp [boundaryBlowupSecond,monomialPair],?_⟩⟩
    simp only [boundaryBlowupSecond,map_pow,aeval_X,Matrix.cons_val_zero,mul_pow,monomialPair,pow_zero,one_mul]
    rw [mul_comm ((X 1 : Poly A 2)^q),mul_assoc,← pow_add,Nat.sub_add_cancel le]
  | leftChild d q le next ih =>
    rename_i v
    have step := terminalPair_mul ih (powerProduct_pow (pathCoordinates next).1 q)
    rw [Nat.gcd_sub_self_left le] at step
    simpa only [AlgHom.comp_apply,boundaryBlowupFirst,map_pow,map_mul,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,
      ← pow_add,Nat.add_sub_of_le le] using step
  | rightChild d q le next ih =>
    rename_i v
    have step := terminalPair_mul ih (powerProduct_pow (pathCoordinates next).2 d)
    rw [Nat.gcd_sub_self_right le] at step
    simpa only [AlgHom.comp_apply,boundaryBlowupSecond,map_pow,map_mul,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow,
      ← pow_add,Nat.add_sub_of_le le,mul_comm ((v (X 1))^d) ((v (X 0))^d)] using step

/-- The original marked coordinates are monomials in the two local
coordinates on every Euclidean chart. -/
theorem euclideanPath_monomialCoordinates {d q : ℕ} {v : Poly A 2 →ₐ[A] Poly A 2} (path : EuclideanPath A d q v) :
    (∃ i j : ℕ, v (X 0) = X 0^i*X 1^j) ∧ (∃ i j : ℕ, v (X 1) = X 0^i*X 1^j) :=
  pathCoordinates path

/-- On a terminal chart the two transformed boundary powers have a common
monomial factor. The exponents of their quotient have the original gcd. -/
theorem euclideanPath_terminalPowers {d q : ℕ} {v : Poly A 2 →ₐ[A] Poly A 2} (path : EuclideanPath A d q v) :
    ∃ i j a b : ℕ, a.gcd b = d.gcd q ∧
      ((v ((X 0)^d) = X 0^i*X 1^j ∧ v ((X 1)^q) = (X 0^i*X 1^j)*(X 0^a*X 1^b)) ∨
       (v ((X 1)^q) = X 0^i*X 1^j ∧ v ((X 0)^d) = (X 0^i*X 1^j)*(X 0^a*X 1^b))) :=
  pathTerminal path

private theorem pathSmoothFaces {R : Type} [CommRing R] [Algebra R A] [IsDomain A] (t : A) {d q : ℕ}
    (cop : d.Coprime q) {v : Poly A 2 →ₐ[A] Poly A 2} (path : EuclideanPath A d q v)
    (good : ∀ a b : ℕ, a.Coprime b →
      regularBoundaryFaces R (C t * monomialPair a b - 1) ∧ regularBoundaryFaces R (C t - monomialPair a b)) :
    smoothBoundaryFaces R (torusClosureIdeal (v (C t*(X 1)^q - (X 0)^d))) := by
  obtain ⟨i,j,a,b,gcd,h⟩ := pathTerminal path
  have ab : a.Coprime b := gcd.trans cop
  rw [map_sub,map_mul,show v (C t) = C t from v.commutes t]
  rcases h with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
  · rw [e₁,e₂]
    let m : Poly A 2 := monomialPair i j
    let M : Poly A 2 := monomialPair a b
    let f := C t*M-1
    change smoothBoundaryFaces R (torusClosureIdeal (C t*(m*M)-m))
    rw [show C t*(m*M)-m = m*f by dsimp [f]; ring]
    have H := (good a b ab).1
    rw [show torusClosureIdeal (m*f) = _ from removeBoundaryMonomial f i j (H.1 0) (H.1 1)]
    exact H.2
  · rw [e₁,e₂]
    let m : Poly A 2 := monomialPair i j
    let M : Poly A 2 := monomialPair a b
    let f := C t-M
    change smoothBoundaryFaces R (torusClosureIdeal (C t*m-m*M))
    rw [show C t*m-m*M = m*f by dsimp [f]; ring]
    have H := (good a b ab).2
    rw [show torusClosureIdeal (m*f) = _ from removeBoundaryMonomial f i j (H.1 0) (H.1 1)]
    exact H.2

/-- An actual open chart at every point of the resolved plane, together
with smoothness of the scheme-theoretic torus closure and its four
coordinate faces on that very chart. -/
def resolvedPlaneFaces (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (d q : ℕ) (f : Poly A 2) : Prop :=
  ∀ y : (planeModification A d q).left, ∃ v : Poly A 2 →ₐ[A] Poly A 2,
    EuclideanPath A d q v ∧ hasPlaneChart A (planeModification A d q).hom y v ∧ smoothBoundaryFaces R (torusClosureIdeal (v f))

theorem euclideanTransverseFaces (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (d q : ℕ) (cop : d.Coprime q) :
    resolvedPlaneFaces R (Polynomial R) d q (C Polynomial.X*(X 1)^q-(X 0)^d) := by
  intro y
  obtain ⟨v,path,chart⟩ := euclideanPlaneAtlas (Polynomial R) d q y
  exact ⟨v,path,chart,pathSmoothFaces Polynomial.X cop path (fun a b _ ↦ transverseTerminalData R a b)⟩

theorem euclideanUnitFaces (k R : Type) [Field k] [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra k R]
    (d q : ℕ) (cop : d.Coprime q) : resolvedPlaneFaces R R d q ((X 1)^q-(X 0)^d) := by
  intro y
  obtain ⟨v,path,chart⟩ := euclideanPlaneAtlas R d q y
  have good := pathSmoothFaces (R := R) (1 : R) cop path
  simp only [map_one,one_mul] at good
  exact ⟨v,path,chart,good (unitTerminalData k R)⟩

end DimensionGrowth.WeilDeformation
