/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFrequencyStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSectionContact
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussMinimalImage
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHessianIncidence
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The codimension-one frequency jump of `Claim.polarSlice`. Normalize the
marked nonzero point before taking its conormal span. The original
singular points contribute only finitely many frequency hyperplanes. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- The hyperplanes with a nonzero singular point in the section,
together with the zero frequency, have codimension at least one.
The computation is valid in every characteristic over an algebraically
closed field. -/
theorem polarFrequency_firstJump_codim {k : Type} [Field k] [IsAlgClosed k] {m : ℕ} {Q F : Poly k m}
    (width : 3≤m) (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3)
    (pairSize : dimAtMost {x | eval x Q=0 ∧ eval x F=0} (m-2:ℕ))
    (isolated : dimAtMost (singularCI ![Q,F]) 1) : codimAtLeast (polarFrequencyJump Q F 0) 1 := by
  classical
  let Y := {x : Vec k m | eval x Q=0 ∧ eval x F=0}
  let S := singularCI (![Q,F] : Fin 2 → Poly k m)
  let points (j : Fin m) := {x∈Y | x j=1}
  let singular (j : Fin m) := {x∈S | x j=1}
  have scaleY (t : k) (x : Vec k m) (hx : x∈Y) : t • x∈Y :=
    ⟨(quad.eval_smul t x).trans (by rw [hx.1,mul_zero]),(cubic.eval_smul t x).trans (by rw [hx.2,mul_zero])⟩
  have scaleS (t : k) (x : Vec k m) (hx : x∈S) : t • x∈S := polarPair_singular_smul quad cubic t x hx
  have chartDim (j : Fin m) : dimAtMost (points j) (m-3:ℕ) := by
    have size : dimAtMost Y ((m-3)+1:ℕ) := by rwa [show m-3+1=m-2 by omega]
    have cut := scalarStable_nonzeroLevel_dimension size (fun t _ ↦ scaleY t) (X j) 1 (by simp)
    simpa only [points,eval_X] using cut
  have finite (j : Fin m) : (singular j).Finite := finiteChart_of_dimAtMost_one S isolated scaleS j
  let hyper (x : Vec k m) := (dotProductEquiv k (Fin m) x).ker
  let singularNormals (j : Fin m) := ⋃ x : singular j, (hyper x.val : Set (Vec k m))
  have singularDim (j : Fin m) : dimAtMost (singularNormals j) (m-1:ℕ) := by
    let : Fintype (singular j) := (finite j).fintype
    apply finiteUnion_dim
    intro x
    have nz : x.val ≠ 0 := by
      intro z
      have last : x.val j=1 := x.property.2
      rw [z] at last
      exact zero_ne_one (show (0:k)=1 from last)
    have rank := (dotProductEquiv k (Fin m) x.val).finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv k _).map_ne_zero_iff.mpr nz)
    rw [finrank_fin_fun] at rank
    change finrank k (hyper x.val)+1=m at rank
    exact Or.inr ⟨_,subspace_affineDim (hyper x.val),by exact_mod_cast (show finrank k (hyper x.val)≤m-1 by omega)⟩
  let P (i : Fin m) : Poly k (m+2) :=
    X ((0:Fin 2).natAdd m)*rename (Fin.castAdd 2) (pderiv i Q)+X ((1:Fin 2).natAdd m)*rename (Fin.castAdd 2) (pderiv i F)
  have value (y : Vec k m) (t : Vec k 2) :
      (fun i ↦ eval (Fin.append y t) (P i))=t 0 • gradientAt Q y+t 1 • gradientAt F y := by
    funext i
    have front : Fin.append y t ∘ Fin.castAdd 2=y := funext (Fin.append_left y t)
    simp [P,eval_rename,front,gradientAt]
  let normals (j : Fin m) := parametrizedImage (points j) P
  have normalDim (j : Fin m) : dimAtMost (normals j) (m-1:ℕ) := by
    apply dimAtMost_of_affineDim_le
    apply (parametrizedImage_dimension (points j) P).trans
    exact (add_le_add_left (affineDim_le_of_dimAtMost (chartDim j)) 2).trans_eq
      (by exact_mod_cast (show m-3+2=m-1 by omega))
  let N (j : Fin m) := singularNormals j ∪ normals j
  have dimN := dimAtMost_iUnion_fin N fun j ↦ dimAtMost_union (singularDim j) (normalDim j)
  have zero : dimAtMost ({0} : Set (Vec k m)) (m-1:ℕ) := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))).trans
      (by exact_mod_cast (Nat.zero_le (m-1))))
  refine Or.inr ⟨by omega,affineDim_le_of_dimAtMost (dimAtMost_subset (T:={0} ∪ ⋃ j,N j) ?_ (dimAtMost_union zero dimN))⟩
  rintro v (origin|large)
  · exact Or.inl origin
  obtain ⟨x,hx,nx⟩ : ∃ x∈polarFrequencySingular Q F v, x≠0 := by
    by_contra! none
    exact large (dimAtMost_zero_of_finite ((Set.finite_singleton _).subset none))
  obtain ⟨j,pivot⟩ := Function.ne_iff.mp nx
  change x j≠0 at pivot
  let y := (x j)⁻¹ • x
  have normalized : y j=1 := inv_mul_cancel₀ pivot
  have back : x j • y=x := smul_inv_smul₀ pivot x
  have qx : eval x Q=0 := hx.1 0
  have fx : eval x F=0 := hx.1 1
  refine Or.inr (Set.mem_iUnion.mpr ⟨j,?_⟩)
  by_cases old : x∈S
  · left
    refine Set.mem_iUnion.mpr ⟨⟨y,scaleS _ x old,normalized⟩,?_⟩
    have linear : v ⬝ᵥ x=0 := by simpa [linForm,dotProduct] using (show eval x (linForm v)=0 from hx.1 2)
    change y ⬝ᵥ v=0
    rw [dotProduct_comm,show y=_ from rfl,dotProduct_smul,linear,smul_zero]
  · right
    have regular : ¬(jacobian ![Q,F] x).rank<2 := by
      intro rank
      apply old
      refine ⟨fun i ↦ ?_,rank⟩
      fin_cases i
      · exact qx
      · exact fx
    obtain ⟨a,b,combination⟩ := polarSection_regularNormal Q F v x hx.2 regular
    have grad (c : k) (w : Vec k m) : gradientAt Q (c • w)=c • gradientAt Q w := by
      funext i
      simpa only [gradientAt,pow_one,Pi.smul_apply,smul_eq_mul] using
        (show (pderiv i Q).IsHomogeneous 1 from quad.pderiv).eval_smul c w
    refine ⟨y,⟨scaleY _ x ⟨qx,fx⟩,normalized⟩,![a*x j,b*(x j)^2],?_⟩
    rw [value]
    change (a*x j) • gradientAt Q y+(b*(x j)^2) • gradientAt F y=v
    rw [←smul_smul,← smul_smul,←grad,←cubicGradient_smul cubic,back]
    exact combination

end DimensionGrowth
