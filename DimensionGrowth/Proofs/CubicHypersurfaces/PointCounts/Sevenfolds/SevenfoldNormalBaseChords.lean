/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricImageFactors
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularPlaneOrthogonal
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import Mathlib.Algebra.MvPolynomial.Funext

/-! Hessian saturation along normal chords. At a rank-three normal
parameter, a chord symmetric about that parameter and ending in two
base points is orthogonal to all free Hessian columns. The rank bound
forces its self-pairing to vanish, so the residual cubic has opposite
values at the two ends. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n t f : ℕ}

private theorem normalQuadric_chordPolar {Q : Poly k t} (hom : Q.IsHomogeneous 2) (z v : Vec k t)
    (plus : eval (z+v) Q=0) (minus : eval (z-v) Q=0) : eval z (polar Q v)=0 := by
  let A := quadricHessian k t Q
  obtain ⟨sym,rows,_⟩ := quadricHessian_spec hom
  have grad : gradientAt Q z=A *ᵥ z := by
    funext i
    change eval z (pderiv i Q)=_
    rw [rows]
    simp [A,linForm,Matrix.mulVec,dotProduct]
  have pos := quadric_normalIncrement hom z v
  have neg := quadric_normalIncrement hom z (-v)
  have even : eval (-v) Q=eval v Q := by simpa using hom.eval_smul (-1:k) v
  rw [plus] at pos
  rw [←sub_eq_add_neg,minus,mulVec_neg,neg_dotProduct,even] at neg
  have zero : (2:k)*((A*ᵥv) ⬝ᵥ z)=0 := by linear_combination neg-pos
  rw [eval_polar_eq_dot_gradient]
  change v ⬝ᵥ gradientAt Q z=0
  rw [grad,sym.dotProduct_mulVec_comm,dotProduct_comm]
  exact (mul_eq_zero.mp zero).resolve_left (by norm_num)

private theorem cubic_chordHessian {F : Poly k n} (hom : F.IsHomogeneous 3) (x v : Vec k n) :
    eval (x+v) F + eval (x-v) F=2*eval x F+v ⬝ᵥ hessian F x *ᵥ v := by
  have even : eval (-v) (polar F x)=eval v (polar F x) := by simpa using (cubicPolar_homogeneous hom x).eval_smul (-1:k) v
  have odd : eval (-v) F = -eval v F := by simpa [pow_succ] using hom.eval_smul (-1:k) v
  have pol : polar F (-v)= -polar F v := by simp [polar,Finset.sum_neg_distrib]
  have self : v ⬝ᵥ hessian F x *ᵥ v=2*eval v (polar F x) := by
    rw [cubicHessian_triple_swap hom,cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul,eval_polar_eq_dot_gradient]
    rfl
  rw [self,sub_eq_add_neg,cubic_add_polars hom x v,cubic_add_polars hom x (-v),even,odd,pol,map_neg]
  ring

/-- At a normal midpoint where the output Jacobian has rank three and
one output is nonzero, the residual cubic values sum to zero on any
two common zeros symmetric about that midpoint. -/
theorem normalModel_baseChord [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k t f) (model : M.hasModel F)
    (z w : Vec k t) (j : Fin f) (active : eval z (M.outputs j)≠0) (rank : 3≤(jacobian M.outputs z).rank)
    (plus : M.mapValue (z+w)=0) (minus : M.mapValue (z-w)=0) :
    eval (z+w) M.residual + eval (z-w) M.residual=0 := by
  obtain ⟨L,onto,values⟩ := model
  change ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual at values
  let T := (LinearMap.snd k (Vec k f) (Vec k t)).comp L
  let U := T.ker
  obtain ⟨x,normal,root,cols,_⟩ := normalModel_mixedHessian_atNormal hom M L onto values id j z active
  let H := hessian F x
  have height : 3≤finrank k (U.map H.mulVecLin) := rank.trans cols
  obtain ⟨v,hv⟩ := onto ((0:Vec k f),w)
  have nv : (L v).2=w := congrArg Prod.snd hv
  have iso (u) (hu : u∈U) (b) (hb : b∈U) : b ⬝ᵥ H *ᵥ u=0 := by
    have eq := normalModel_mixedPair hom M L values x u b (show (L u).2=0 from hu)
    rw [show (L b).2=0 from hb] at eq
    change dot b (hessian F x *ᵥ u)=0
    simpa only [polar,Pi.zero_apply,zero_smul,Finset.sum_const_zero,map_zero] using eq
  have ortho (u) (hu : u∈U) : v ⬝ᵥ H *ᵥ u=0 := by
    have eq := normalModel_mixedPair hom M L values x u v (show (L u).2=0 from hu)
    rw [nv,normal] at eq
    let D : Poly k t →ₗ[k] Poly k t := ∑ i,w i • (pderiv i).toLinearMap
    have der (q : Poly k t) : polar q w=D q := by simp [D,polar]
    rw [der,map_sum,map_sum] at eq
    apply eq.trans
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul,smul_eq_C_mul,map_mul,←der,normalQuadric_chordPolar (M.quadratic i) z w
      (congrFun plus i) (congrFun minus i),mul_zero]
  have self : v ⬝ᵥ H *ᵥ v=0 := by
    by_contra ne
    have high := hessian_extraDiagonal H (hessian_isSymm F x) U iso v ortho ne
    have small : H.rank≤6 := on x root
    omega
  have sum := cubic_chordHessian hom x v
  rw [root,self,mul_zero,zero_add,values,values,map_add,map_sub,Prod.snd_add,Prod.snd_sub,normal,nv,plus,minus] at sum
  simpa [dot] using sum

/-- If the outputs vanish on two complementary normal subspaces, the
rank bound on the original cubic forces the residual cubic to vanish
on both of them as well. No condition on its coefficients is assumed. -/
theorem normalModel_residualOnComplementaryBase [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k t f) (model : M.hasModel F)
    (many : 4≤f) (P : Vec k t →ₗ[k] Vec k t) (proj : ∀ x,P (P x)=P x)
    (base₁ : ∀ x,M.mapValue (P x)=0) (base₂ : ∀ x,M.mapValue (x-P x)=0) :
    ∀ x,eval (P x) M.residual=0 ∧ eval (x-P x) M.residual=0 := by
  classical
  let R : Vec k t →ₗ[k] Vec k t := LinearMap.id-P
  let j : Fin f := ⟨0,by omega⟩
  obtain ⟨g,ng,generic⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent many
  let Z := linearPullback P M.residual+linearPullback R M.residual
  have nz : g*M.outputs j≠0 := mul_ne_zero ng (M.independent.ne_zero j)
  have baseDouble (v : Vec k t) (v0 : M.mapValue v=0) : M.mapValue ((2:k) • v)=0 :=
    funext fun i ↦ ((M.quadratic i).eval_smul 2 v).trans (by rw [show eval v (M.outputs i)=0 from congrFun v0 i,mul_zero]; rfl)
  have prod : (g*M.outputs j)*Z=0 := MvPolynomial.funext (fun x ↦ by
    by_cases van : eval x (g*M.outputs j)=0
    · rw [map_mul,van,zero_mul,map_zero]
    rw [map_mul] at van
    let w := P x-R x
    have plus : x+w=(2:k) • P x := by change x+(P x-(x-P x))=_; rw [two_smul]; abel
    have minus : x-w=(2:k) • R x := by change x-(P x-(x-P x))=_; rw [two_smul]; change _=(x-P x)+(x-P x); abel
    have chord := normalModel_baseChord hom on M model x w j (right_ne_zero_of_mul van) (generic x (left_ne_zero_of_mul van))
      (plus ▸ baseDouble _ (base₁ x)) (minus ▸ baseDouble _ (base₂ x))
    rw [plus,minus,M.cubic.eval_smul,M.cubic.eval_smul,←mul_add] at chord
    have eq := (mul_eq_zero.mp chord).resolve_left (by norm_num)
    rw [map_mul,map_zero]
    exact mul_eq_zero_of_right _ (by simpa [Z,eval_linearPullback] using eq))
  have zero := (mul_eq_zero.mp prod).resolve_left nz
  have both (x : Vec k t) : eval (P x) M.residual+eval (R x) M.residual=0 := by
    simpa [Z,eval_linearPullback] using congrArg (eval x) zero
  have origin : eval (0 : Vec k t) M.residual=0 := by rw [eval_zero]; exact M.cubic.coeff_eq_zero (d:=0) (by simp)
  intro x
  have zR : R (P x)=0 := sub_eq_zero.mpr (proj x).symm
  have one := both (P x)
  rw [proj,zR,origin,add_zero] at one
  exact ⟨one,by change eval (R x) M.residual=0; simpa only [one,zero_add] using both x⟩

end DimensionGrowth
