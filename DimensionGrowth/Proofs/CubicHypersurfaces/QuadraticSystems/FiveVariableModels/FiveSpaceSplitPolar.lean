/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalHessianKernel
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Ground-field boundary factors of a degenerate polar pencil.
At a split member of maximal rank every other member vanishes on
the intersection of its two factor hyperplanes. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- The common zero space of the factors of a split maximal-rank
member is contained in every other member of the pencil. -/
theorem maximalSplitQuadric_commonBoundary {P Q : Poly k n} (hp : P.IsHomogeneous 2) (hq : Q.IsHomogeneous 2)
    (a b : Vec k n) (factor : P = linForm a*linForm b) (maximal : ∀ t : k, effective (P+t • Q) ≤ effective P)
    {x : Vec k n} (ax : a ⬝ᵥ x=0) (bx : b ⬝ᵥ x=0) : eval x Q=0 := by
  let M := quadricHessian k n P
  let N := quadricHessian k n Q
  obtain ⟨sym,rows,_⟩ := quadricHessian_spec hp
  have value (u : Vec k n) : eval x (linForm u)=u ⬝ᵥ x := by simp [linForm,dotProduct]
  have kill : M *ᵥ x=0 := by
    funext i
    change M i ⬝ᵥ x=0
    rw [← value,show linForm (M i)=pderiv i P from (rows i).symm,factor,pderiv_mul]
    simp [value,ax,bx]
  have bound (t : k) : (M+t • N).rank ≤ M.rank := by
    have hom : (P+t • Q).IsHomogeneous 2 := by rw [smul_eq_C_mul]; exact hp.add (hq.C_mul _)
    simpa only [M,N,← map_smul,← map_add,quadricHessian_rank_effective hom,
      quadricHessian_rank_effective hp] using maximal t
  have orth := symmetricPencil_kernelPair M N sym bound kill kill
  have diag := (quadricHessian_spec hq).2.2 x
  change x ⬝ᵥ N *ᵥ x = 2*eval x Q at diag
  exact (mul_eq_zero.mp (diag.symm.trans orth)).resolve_left (NeZero.ne (2:k))

/-- On a chart of either factor hyperplane, the other factor divides
the restriction of every pencil member. The second factor is also a
linear form over the same ground field. -/
theorem splitPolar_factorOnHyperplane {m : ℕ} {P Q : Poly k n} (hp : P.IsHomogeneous 2)
    (hq : Q.IsHomogeneous 2) (a b : Vec k n) (factor : P=linForm a*linForm b)
    (maximal : ∀ t : k, effective (P+t • Q) ≤ effective P) (J : Vec k m →ₗ[k] Vec k n)
    (into : ∀ z, a ⬝ᵥ J z=0) (c : Vec k m) (nc : c ≠ 0) (partner : ∀ z, b ⬝ᵥ J z=c ⬝ᵥ z) :
    ∃ d : Vec k m, linearPullback J Q = linForm c*linForm d := by
  let L := linForm c
  have one : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have divides := linForm_dvd_of_vanish c nc (linearPullback J Q) fun x hx ↦
    (eval_linearPullback ..).trans (maximalSplitQuadric_commonBoundary hp hq a b factor maximal (into x) ((partner x).trans hx))
  obtain ⟨r,eq⟩ := divides
  obtain ⟨d,co⟩ := homogeneous_one (homogeneousComponent_mem 1 r)
  have piece : homogeneousComponent 2 (r*L) = homogeneousComponent 1 r * L :=
    weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (R:=k) (w:=(1 : Fin m → ℕ)) (f:=r) (q:=L) (i:=1) (n:=2) one (by decide)
  refine ⟨d,?_⟩
  calc
    _ = homogeneousComponent 2 (linearPullback J Q) := (homogeneousComponent_eq_self (homogeneous_linearPullback J hq)).symm
    _ = homogeneousComponent 2 (r*L) := congrArg _ (eq.trans (mul_comm ..))
    _ = _ := piece.trans (by rw [co,mul_comm])

/-- Inside the common boundary the cubic itself is invariant under
the entire descended singular space. This supplies the translation
hypothesis of DIVFLAG before choosing its short subspace. -/
theorem maximalSplitPolar_boundaryInvariant {F : Poly k n} (hom : F.IsHomogeneous 3)
    (A : Submodule k (Vec k n)) (sing : (A : Set _) ⊆ singularCone F) {h : Vec k n} (hh : h ∈ A)
    (a b : Vec k n) (factor : polar F h = linForm a*linForm b)
    (maximal : ∀ u ∈ A, effective (polar F u) ≤ effective (polar F h)) :
    ∀ x : Vec k n, a ⬝ᵥ x=0 → b ⬝ᵥ x=0 → ∀ u ∈ A, eval (x+u) F=eval x F := by
  intro x ax bx u hu
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  have pencil (t : k) : polar F h+t • polar F u=polar F (h+t • u) := by
    change D h+t • D u=D (h+t • u)
    rw [map_add,map_smul]
  have vanish := maximalSplitQuadric_commonBoundary (cubicPolar_homogeneous hom h) (cubicPolar_homogeneous hom u)
    a b factor (fun t ↦ pencil t ▸ maximal _ (A.add_mem hh (A.smul_mem t hu))) ax bx
  have zero : gradientAt F u=0 := funext (sing hu).2
  rw [cubic_add_polars hom,vanish,(sing hu).1,eval_polar_eq_dot_gradient,zero]
  simp [dot]

/-- Every singular translation direction lies in both ground-field
factor hyperplanes, even before imposing a generic-rank condition. -/
theorem splitPolar_radicalInFactors {F : Poly k n} (hom : F.IsHomogeneous 3)
    (A : Submodule k (Vec k n)) (sing : (A : Set _) ⊆ singularCone F) {h : Vec k n} (hh : h ∈ A)
    (a b : Vec k n) (na : a ≠ 0) (nb : b ≠ 0) (factor : polar F h=linForm a*linForm b) :
    ∀ u ∈ A, a ⬝ᵥ u=0 ∧ b ⬝ᵥ u=0 := by
  intro u hu
  have value (v z : Vec k n) : eval z (linForm v)=v ⬝ᵥ z := by simp [linForm,dotProduct]
  have shift (x : Vec k n) : (a ⬝ᵥ x+a ⬝ᵥ u)*(b ⬝ᵥ x+b ⬝ᵥ u)=(a ⬝ᵥ x)*(b ⬝ᵥ x) := by
    simpa only [factor,map_mul,value,dotProduct_add] using singularSpace_radicalPolarShift hom A sing hh hu x
  have both : (a ⬝ᵥ u)*(b ⬝ᵥ u)=0 := by simpa using shift 0
  rcases mul_eq_zero.mp both with ax | bx
  · obtain ⟨j,nj⟩ := Function.ne_iff.mp na
    change a j ≠ 0 at nj
    have eq := shift (Pi.single j 1)
    simp [ax] at eq
    exact ⟨ax,eq.resolve_right nj⟩
  · obtain ⟨j,nj⟩ := Function.ne_iff.mp nb
    change b j ≠ 0 at nj
    have eq := shift (Pi.single j 1)
    simp [bx] at eq
    exact ⟨eq.resolve_right nj,bx⟩

end DimensionGrowth
