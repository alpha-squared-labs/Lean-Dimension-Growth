/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagSquareOriginal
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.RepeatedBoundaryDimension
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames

/-! The squarefree boundary test in the quadric-span count in effective rank nine. In a rank-six square
presentation, singular codimension three forces a nonzero W³ or ZW²
coefficient of the actual residual cubic. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NineRegular

private theorem binaryBoundaryFactor {k : Type} [Field k] {c : Poly k 3} (hom : c.IsHomogeneous 3)
    (hc : squareW3 c=0) (hl : squareLinearZ c=0) :
    ∃ a b : k,∀ z w : k,eval ![0,z,w] c=z^2*(a*z+b*w) := by
  let a := eval ![0,1,0] c
  let b := c.coeff (Finsupp.single (1:Fin 3) 2+Finsupp.single 2 1)
  refine ⟨a,b,?_⟩
  intro z w
  have coords (t : k) : Fin.snoc (α:=fun _ : Fin 3 ↦ k) ![0,z] t=![0,z,t] := by
    funext i;fin_cases i <;> simp [Fin.snoc]
  have base : eval ![0,z,0] c=z^3*a := by
    rw [←hom.eval_smul]
    apply congrArg (fun v ↦ eval v c)
    funext i;fin_cases i <;> simp
  have val := squareMomentCubic_decompose c hom ![0,z] w
  rw [coords,coords,base] at val
  rw [val]
  simp [squareWLinear,squareWQuadratic,hc,hl,b]
  ring

/-- A cubic cannot acquire a repeated coordinate factor on a ground
coordinate hyperplane: the finite-field equality interpolates before
base change, even though the input model is given by point values. -/
private theorem noCoordinateDoubleFactor {k : Type} [Field k] [Fintype k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) (size : 3≤Fintype.card k)
    (i j : Fin n) (L : Poly k n) (lh : L.IsHomogeneous 1) :
    ¬ ∀ x : Vec k n,x i=0 → eval x F=(x j)^2*eval x L := by
  classical
  intro van
  let D := Matrix.diagonal (fun l : Fin n ↦ if l=i then (0:k) else 1)
  let P := D.mulVecLin
  have atZero (x : Vec k n) : P x i=0 := by simp [P,D,Matrix.mulVec_diagonal]
  let T := X j^2*L
  have th : T.IsHomogeneous 3 := ((isHomogeneous_X k j).pow 2).mul lh
  have eq : linearPullback P F=linearPullback P T := by
    apply (homogeneous_linearPullback P hom).funext_of_le_card (homogeneous_linearPullback P th) _
      (by rw [Cardinal.mk_fintype];exact_mod_cast size)
    intro x
    simpa only [eval_linearPullback,T,map_mul,map_pow,eval_X] using van (P x) (atZero x)
  let η := algebraMap k (Alg k)
  let R := (P.toMatrix'.map η).mulVecLin
  have ext : linearPullback R (geometric F)=linearPullback R (geometric T) := by
    simpa only [geometric,linearPullback_baseChange] using congrArg (MvPolynomial.map η) eq
  apply codimThree_noSquaredLinearFactor hom cod (X i) (X j) (geometric L) (isHomogeneous_X _ _) (X_ne_zero i)
    (isHomogeneous_X _ _) (lh.map _)
  intro x hx
  have yz : x i=0 := by simpa only [eval_X] using hx
  have fix : R x=x := by
    funext l
    by_cases same : l=i <;> simp [R,P,D,Matrix.mulVec_diagonal,same,yz]
  have evaluate := congrArg (eval x) ext
  simpa [eval_linearPullback,fix,T,geometric,η] using evaluate

theorem squareOutput_leading_of_codim {k : Type} [Field k] [Fintype k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) (size : 3≤Fintype.card k)
    (M : Mat k 6) (e : Vec k 6) (c : Poly k 3) (hc : c.IsHomogeneous 3)
    (model : ∀ (x : Vec k 6) (t : Vec k 3),eval (Fin.append x t) F=
      t 0*quad M x+2*(t 1)^2*dot e x+eval t c) : squareW3 c≠0 ∨ squareLinearZ c≠0 := by
  by_contra! van
  obtain ⟨a,b,fac⟩ := binaryBoundaryFactor hc van.1 van.2
  let E := (dotProductEquiv k (Fin 6) e).comp (LinearMap.funLeft k k (Fin.castAdd 3))
  let l : Vec k 9 →ₗ[k] k := (2:k) • E+a • LinearMap.proj 7+b • LinearMap.proj 8
  apply noCoordinateDoubleFactor hom cod size 6 7 (functionalPolynomial l) (functionalPolynomial_hom _)
  intro v hv
  let x := front (m:=6) (n:=3) v
  let t := back (m:=6) (n:=3) v
  have coords : t=![0,v 7,v 8] := by
    funext i;fin_cases i
    · exact hv
    · rfl
    · rfl
  have onBoundary := model x t
  rw [show Fin.append x t=v from Fin.append_castAdd_natAdd,coords,fac] at onBoundary
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,zero_mul,zero_add] at onBoundary
  rw [onBoundary,eval_functionalPolynomial]
  change 2*(v 7)^2*dot e x+(v 7)^2*(a*v 7+b*v 8)=(v 7)^2*(2*dot e x+a*v 7+b*v 8)
  ring

end DimensionGrowth.NineRegular
