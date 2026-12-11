/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HessianRankLocus
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.Funext

/-! In a full normal presentation the Hessian kernel incidence embeds
linearly in the equal-gradient incidence. The midpoint and half-chord are
taken in the original coordinates of the cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] {n f t : ℕ}

private theorem functionalPolar (l : Module.Dual k (Vec k n)) (x v : Vec k n) :
    eval x (polar (functionalPolynomial l) v)=l v := by
  rw [←eval_functionalPolynomial l v]
  simp only [polar,functionalPolynomial,pderiv_linForm,map_sum,smul_eq_C_mul,map_mul,eval_C]
  simp only [linForm,map_sum,map_mul,eval_C,eval_X]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

private theorem evaluatedPolar [Infinite k] {F : Poly k n} (M : NormalForms k t f)
    (L : Vec k n →ₗ[k] Vec k f × Vec k t)
    (values : ∀ z,eval z F=dot (L z).1 (M.mapValue (L z).2)+eval (L z).2 M.residual)
    (x v : Vec k n) :
    eval x (polar F v) =
      (∑ i, ((L x).1 i * eval (L x).2 (polar (M.outputs i) (L v).2) +
        eval (L x).2 (M.outputs i) * (L v).1 i)) + eval (L x).2 (polar M.residual (L v).2) := by
  let D : Derivation k (Poly k n) (Poly k n) := ∑ i,v i • pderiv i
  have der (P : Poly k n) : D P=polar P v := by simp [D,polar]
  let T := (LinearMap.snd k (Vec k f) (Vec k t)).comp L
  let a (i : Fin f) := (LinearMap.proj i).comp ((LinearMap.fst k (Vec k f) (Vec k t)).comp L)
  have formula : F=(∑ i,functionalPolynomial (a i)*linearPullback T (M.outputs i))+linearPullback T M.residual := by
    apply MvPolynomial.funext
    intro y
    simp only [map_add,map_sum,map_mul,eval_functionalPolynomial,eval_linearPullback]
    exact values y
  rw [←der,formula,map_add,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul]
  simp only [map_add,map_sum,der,polar_linearPullback,map_mul,
    eval_functionalPolynomial,eval_linearPullback,functionalPolar]
  rfl

private theorem splitGradient_eq [Infinite k] {F : Poly k n} (M : NormalForms k t f)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k t))
    (values : ∀ z,eval z F=dot (e z).1 (M.mapValue (e z).2)+eval (e z).2 M.residual)
    (x y : Vec k n) (same : gradientAt F x=gradientAt F y) :
    M.mapValue (e x).2=M.mapValue (e y).2 ∧
      (jacobian M.outputs (e x).2)ᵀ *ᵥ (e x).1 + gradientAt M.residual (e x).2 =
      (jacobian M.outputs (e y).2)ᵀ *ᵥ (e y).1 + gradientAt M.residual (e y).2 := by
  classical
  have test (a : Vec k f) (z : Vec k t) :
      eval x (polar F (e.symm (a,z)))=eval y (polar F (e.symm (a,z))) := by
    rw [eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient,same]
  have entries (a : Vec k f) (z : Vec k t) := test a z
  simp only [M.evaluatedPolar e.toLinearMap values] at entries
  simp only [LinearEquiv.coe_toLinearMap,e.apply_symm_apply,eval_polar_eq_dot_gradient] at entries
  constructor
  · funext i
    change eval (e x).2 (M.outputs i)=eval (e y).2 (M.outputs i)
    simpa [dot,Pi.single_apply,mul_ite] using entries (Pi.single i 1) 0
  · funext j
    simpa [dot,Pi.single_apply,ite_mul,jacobian,mulVec,dotProduct,gradientAt,mul_comm] using
      entries 0 (Pi.single j 1)

private def chordEquiv (k : Type) [Field k] [NeZero (2:k)] (n : ℕ) :
    (Vec k n × Vec k n) ≃ₗ[k] (Vec k n × Vec k n) := by
  let U := LinearMap.fst k (Vec k n) (Vec k n)
  let V := LinearMap.snd k (Vec k n) (Vec k n)
  let L := (U+V).prod (U-V)
  apply LinearEquiv.ofInjectiveEndo L
  intro a b eq
  have sum : a.1+a.2=b.1+b.2 := congrArg Prod.fst eq
  have sub : a.1-a.2=b.1-b.2 := congrArg Prod.snd eq
  have first : a.1=b.1 := by
    funext i
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    have p := congrFun sum i
    have q := congrFun sub i
    simp only [Pi.add_apply,Pi.sub_apply] at p q
    linear_combination p+q
  exact Prod.ext first (add_left_cancel (first ▸ sum))

/-- The midpoint and half-chord inject Hessian kernel pairs linearly
into the equal-gradient incidence of a normal presentation. -/
theorem hessianPairs_dimension_of_gradientPairs [IsAlgClosed k] [NeZero (2:k)] {F : Poly k (f+t)}
    (M : NormalForms k t f) (model : M.hasModel F) (hom : F.IsHomogeneous 3) {d : ℕ}
    (cap : dimAtMost M.gradientPairs d) : dimAtMost (hessianKernelPairs F) d := by
  obtain ⟨L,onto,values⟩ := model
  have rank : finrank k (Vec k (f+t))=finrank k (Vec k f × Vec k t) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mpr onto,onto⟩
  let reorder := LinearEquiv.prodProdProdComm k (Vec k f) (Vec k t) (Vec k f) (Vec k t)
  let join := ((splitEndpointCoordinates k f f).symm.prodCongr (splitEndpointCoordinates k t t).symm).trans
    (splitEndpointCoordinates k (f+f) (t+t)).symm
  let P := (((splitEndpointCoordinates k (f+t) (f+t)).trans (chordEquiv k (f+t))).trans
    (e.prodCongr e)).trans (reorder.trans join)
  have maps (z) (hz : z∈hessianKernelPairs F) : P z ∈ M.gradientPairs := by
    let h : Vec k (f+t) := front z
    let u : Vec k (f+t) := back z
    have ker : (hessian F h) *ᵥ u=0 := hz
    have even : gradientAt F (-u)=gradientAt F u := by simpa using cubicGradient_smul hom (-1:k) u
    have equal : gradientAt F (h+u)=gradientAt F (h-u) := by
      rw [sub_eq_add_neg,cubicGradient_add hom,cubicGradient_add hom,mulVec_neg,ker,even,neg_zero]
    let x := e (h+u)
    let y := e (h-u)
    have rel := M.splitGradient_eq e values (h+u) (h-u) equal
    change Fin.append (Fin.append x.1 y.1) (Fin.append x.2 y.2) ∈ M.gradientPairs
    have fstAppend {i j : ℕ} (s : Vec k i) (v : Vec k j) : front (Fin.append s v)=s :=
      funext (Fin.append_left s v)
    have sndAppend {i j : ℕ} (s : Vec k i) (v : Vec k j) : back (Fin.append s v)=v :=
      funext (Fin.append_right s v)
    simpa only [gradientPairs,Set.mem_ofPred_eq,fstAppend,sndAppend,x,y] using rel
  exact dimAtMost_of_affineDim_le _ ((linearImage_dimension_le _ _ P.toLinearMap P.symm.toLinearMap maps
    (fun z _ ↦ P.symm_apply_apply z)).trans (affineDim_le_of_dimAtMost cap))

/-- The kernel incidence of the actual cubic in its original variables
has dimension at most twice the number of free coordinates. -/
theorem baseFree_hessianPairs_dimension [IsAlgClosed k] [NeZero (2:k)] {F : Poly k (f+t)}
    (M : NormalForms k t f) (model : M.hasModel F) (free : M.base=∅) (hom : F.IsHomogeneous 3) :
    dimAtMost (hessianKernelPairs F) ((f+f : ℕ) : ℤ) :=
  M.hessianPairs_dimension_of_gradientPairs model hom (M.baseFree_gradientPairs_dimension free)

end DimensionGrowth.NormalForms
