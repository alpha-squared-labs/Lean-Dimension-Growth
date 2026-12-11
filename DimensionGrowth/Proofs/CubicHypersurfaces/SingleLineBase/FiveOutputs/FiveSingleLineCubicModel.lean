/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTernaryFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveOutputsSingleLineCount
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The five quaternary outputs of a single-line system of smaller
image admit a common coordinate presentation on the original cubic.
In singular codimension three the residual is nonsingular at the
first coordinate axis. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def fiveSingleLineRadicalModel {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  ∃ G : Poly k 4,G.IsHomogeneous 3 ∧ Pi.single 0 1∉singularCone G ∧
    presents F (fun p : Vec k 5 × Vec k 4 ↦ dot p.1 (ternarySquareCentreMap (Fin.tail p.2))+eval p.2 G)

/-- The standard five quaternary quadrics use the three tail coordinates. -/
@[expose] def fiveSingleLineNormal {k : Type} [Field k] [Infinite k] (G : Poly k 4)
    (cubic : G.IsHomogeneous 3) : NormalForms k 4 5 := by
  let Q := ternarySquareCentreNormalForms k
  let P : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.funLeft k k Fin.succ
  let φ := linearPullback P
  have inj : Function.Injective φ := by
    intro A B eq
    apply MvPolynomial.funext
    intro x
    have val := congrArg (eval (Fin.cons 0 x)) eq
    simpa only [φ,eval_linearPullback,show P (Fin.cons 0 x)=x from funext fun i ↦ Fin.cons_succ (α:=fun _ : Fin 4 ↦ k) 0 x i] using val
  exact ⟨φ ∘ Q.outputs,fun i ↦ homogeneous_linearPullback _ (Q.quadratic i),
    Q.independent.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr inj),G,cubic⟩

theorem fiveSingleLineNormal_value {k : Type} [Field k] [Infinite k] (G : Poly k 4) (cubic : G.IsHomogeneous 3)
    (x : Vec k 4) : (fiveSingleLineNormal G cubic).mapValue x=ternarySquareCentreMap (Fin.tail x) :=
  (funext (fun i ↦ eval_linearPullback (LinearMap.funLeft k k Fin.succ) x
    ((ternarySquareCentreNormalForms k).outputs i))).trans (ternarySquareCentreNormalForms_value _)

theorem fiveSingleLine_ternaryPresentation {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
    {F : Poly k n} (M : NormalForms k 4 5) (model : M.hasModel F) (line : singleLine M.base)
    (small : ¬M.genericallyFinite) : ∃ G : Poly k 4,G.IsHomogeneous 3 ∧
      presents F (fun p : Vec k 5 × Vec k 4 ↦ dot p.1 (ternarySquareCentreMap (Fin.tail p.2))+eval p.2 G) := by
  obtain ⟨J,T,outputs⟩ := fiveSingleLine_smallImage_ternaryFrame M line small
  let tail : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.funLeft k k Fin.succ
  let cut := tail.prod (LinearMap.proj (R:=k) (φ:=fun _ : Fin 4 ↦ k) 0)
  have onto : Function.Surjective cut := fun ⟨u,a⟩ ↦
    ⟨Fin.cons a u,Prod.ext (funext fun i ↦ Fin.cons_succ (α:=fun _ : Fin 4 ↦ k) a u i) (by rfl)⟩
  have dim : finrank k (Vec k 4)=finrank k (Vec k 3 × k) := by simp [finrank_prod]
  let C := LinearEquiv.ofBijective cut ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩
  let E := C.trans J
  let G := linearPullback E.toLinearMap M.residual
  obtain ⟨L,sur,values⟩ := model
  let A := (rankTwoDualFrame T).prodCongr E.symm
  refine ⟨G,homogeneous_linearPullback _ M.cubic,A.toLinearMap.comp L,A.surjective.comp sur,fun x ↦ ?_⟩
  let z := E.symm (L x).2
  have orig : J (Fin.tail z,z 0)=(L x).2 := E.apply_symm_apply _
  have read := outputs (Fin.tail z) (z 0)
  rw [orig] at read
  change eval x F=dot (rankTwoDualFrame T (L x).1) (ternarySquareCentreMap (Fin.tail z))+eval z G
  rw [values,←read,rankTwoDualFrame_pair,show eval z G=eval (L x).2 M.residual from
    (eval_linearPullback E.toLinearMap z _).trans (congrArg (fun t ↦ eval t M.residual) (E.apply_symm_apply _))]

theorem fiveSingleLine_radicalModel {K : Type} [Field K] [CharZero K] {n : ℕ}
    {F : Poly K n} (cod : singularCodim F 3) (M : NormalForms (Alg K) 4 5)
    (model : M.hasModel (geometric F)) (line : singleLine M.base) (small : ¬M.genericallyFinite) :
    fiveSingleLineRadicalModel (geometric F) := by
  obtain ⟨G,cubic,L,sur,values⟩ := fiveSingleLine_ternaryPresentation M model line small
  let k := Alg K
  let Q := ternarySquareCentreNormalForms k
  let P : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.funLeft k k Fin.succ
  let N := fiveSingleLineNormal G cubic
  have out := fiveSingleLineNormal_value G cubic
  have form : N.hasModel (geometric F) := ⟨L,sur,fun x ↦ by
    change eval x (geometric F)=dot (L x).1 (N.mapValue (L x).2)+eval (L x).2 G
    rw [out];exact values x⟩
  let v : Vec k 4 := Pi.single 0 1
  have nv : v≠0 := fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa [v] using congrFun h 0)
  have pv : P v=0 := by funext i; simp [v,P]
  have base : N.mapValue v=0 := (out v).trans (by change ternarySquareCentreMap (P v)=0;rw [pv,←ternarySquareCentreNormalForms_value];exact Q.quadraticValue_origin)
  have jz : jacobian N.outputs v=0 := by
    ext i j
    change gradientAt (linearPullback P (Q.outputs i)) v j=0
    rw [gradientAt_linearPullback,pv]
    have zero (h : Fin 3) : gradientAt (Q.outputs i) 0 h=0 := by
      have hom : (pderiv h (Q.outputs i)).IsHomogeneous 1 := (Q.quadratic i).pderiv
      simpa [gradientAt] using hom.eval_smul (0:k) (0 : Vec k 3)
    simp only [zero,zero_mul,Finset.sum_const_zero]
  exact ⟨G,cubic,quaternaryRadical_residual_nonsingular cod N form v nv base jz,L,sur,values⟩

end DimensionGrowth
