/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputFlagCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputBinaryCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.Algebra.MvPolynomial.Funext

/-! The three common free slopes descend to a basis of binary
quadrics. The remaining ternary cubic is zero precisely on the
already estimated branch where the original cubic vanishes on the hull. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Since the restriction to every translate of the geometric free
plane is affine, its formal directional derivative equals its finite
difference, including in characteristic three. -/
theorem endpointFreeSlope_polar {n f t : ℕ} (E : Endpoint k n f t)
    (u : Vec (Alg k) n) (free : u ∈ geometricEndpointFreePlane E) (x : Vec (Alg k) n) :
    eval x (polar (geometric E.F) u) = endpointFreeSlope E x u := by
  obtain ⟨p,values,slope⟩ := affineLine_polar_evaluation (geometric E.F) x u
  let c := eval x (geometric E.F)
  let m := endpointFreeSlope E x u
  have eq : p = Polynomial.C c + Polynomial.X * Polynomial.C m := by
    apply Polynomial.funext
    intro s
    rw [values,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X]
    have h := endpointFreeSlope_eq E (s • u) ((geometricEndpointFreePlane E).smul_mem s free) x
    rw [map_smul,smul_eq_mul] at h
    change _ = eval x (geometric E.F) + s * endpointFreeSlope E x u
    linear_combination h
  simpa [eq] using (slope 0).symm

private theorem extendAxis {K : Type} [Field K] (ι : k →+* K) {n : ℕ} (i : Fin n) :
    extendVec ι (Pi.single i 1 : Vec k n) = Pi.single i 1 := by
  funext j
  simp [extendVec,Pi.single_apply,apply_ite]

private theorem geometricPullback_value {m n : ℕ} (L : Vec k m →ₗ[k] Vec k n)
    (A : Vec (Alg k) m →ₗ[Alg k] Vec (Alg k) n)
    (over : ∀ x, A (extendVec (algebraMap k (Alg k)) x) = extendVec (algebraMap k (Alg k)) (L x))
    (P : Poly k n) (z : Vec (Alg k) m) :
    eval z (geometric (linearPullback L P)) = eval (A z) (geometric P) := by
  let ι := algebraMap k (Alg k)
  have extMap (x) : (L.toMatrix'.map ι).mulVecLin (extendVec ι x) = extendVec ι (L x) := by
    rw [←L.toMatrix'_mulVec x]
    exact funext fun i ↦ (ι.map_mulVec L.toMatrix' x i).symm
  have equal : (L.toMatrix'.map ι).mulVecLin = A := by
    apply (Pi.basisFun (Alg k) (Fin m)).ext
    intro i
    rw [Pi.basisFun_apply,←extendAxis ι,extMap,over]
  rw [geometric,linearPullback_baseChange,show (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin = A from equal,
    eval_linearPullback]
  rfl

private theorem extendPolar {n : ℕ} (F : Poly k n) (u : Vec k n) :
    geometric (polar F u) = polar (geometric F) (extendVec (algebraMap k (Alg k)) u) := by
  simp only [geometric,polar,extendVec,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map]

private theorem extendFreezeZero {m s : ℕ} (P : Poly k (m+s)) :
    geometric (freezeTrailing (0:Vec k s) P) = freezeTrailing (0:Vec (Alg k) s) (geometric P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [geometric,freezeTrailing]
  | add P Q hP hQ => simpa only [geometric,map_add] using congrArg₂ (·+·) hP hQ
  | mul_X P i hP =>
    simp only [geometric,map_mul,MvPolynomial.map_X] at hP ⊢
    rw [hP]
    congr 1
    cases i using Fin.addCases <;> simp [freezeTrailing,Fin.append_left,Fin.append_right]

private def flagTail (k : Type) [Field k] : Vec k 2 →ₗ[k] Vec k 5 :=
  (splitEndpointCoordinates k 3 2).symm.toLinearMap.comp (LinearMap.inr k (Vec k 3) (Vec k 2))

private theorem extendFlagTail {K : Type} [Field K] (ι : k →+* K) (z : Vec k 2) :
    flagTail K (extendVec ι z) = extendVec ι (flagTail k z) := by
  funext i
  change Fin.append (0:Vec K 3) (extendVec ι z) i = ι (Fin.append (0:Vec k 3) z i)
  cases i using Fin.addCases (m := 3) (n := 2) <;> simp [extendVec,Fin.append_left,Fin.append_right]

private theorem dualCoordinates {K : Type} [Field K] {n : ℕ} (L : Module.Dual K (Vec K n)) (v : Vec K n) :
    L v = dot v (fun i ↦ L (Pi.single i 1)) := by
  calc
    _ = L (∑ i, (Pi.basisFun K (Fin n)).repr v i • (Pi.basisFun K (Fin n)) i) :=
      congrArg L ((Pi.basisFun K (Fin n)).sum_repr v).symm
    _ = _ := by simp [dot]

/-- Restricting the original cubic and its polars in a rational flag
gives the binary basis and ternary top term required by the radial sum. -/
theorem endpointFourOutput_flagPolynomials (E : Endpoint k 8 4 4) (two : (2:Alg k) ≠ 0)
    (indep : LinearIndependent (Alg k) E.H)
    (e : Vec k 8 ≃ₗ[k] (Vec k 3 × Vec k (3+2)))
    (R : Vec (Alg k) 8 ≃ₗ[Alg k] (Vec (Alg k) 3 × Vec (Alg k) (3+2)))
    (over : ∀ v, R (extendVec (algebraMap k (Alg k)) v) =
      (extendVec (algebraMap k (Alg k)) (e v).1,extendVec (algebraMap k (Alg k)) (e v).2))
    (core : ∀ a, R.symm (a,0) ∈ endpointGaloisCore E)
    (hull : ∀ w, back (R w).2 = (0 : Vec (Alg k) 2) ↔ w ∈ endpointGaloisHull E)
    (proper : ¬∀ w ∈ endpointGaloisHull E, eval w (geometric E.F) = 0) :
    ∃ (Q : Fin 3 → Poly k 2) (G : Poly k 5),
      (∀ i, (Q i).IsHomogeneous 2) ∧ LinearIndependent k Q ∧ G.IsHomogeneous 3 ∧
      freezeTrailing (m := 3) (0 : Vec k 2) G ≠ 0 ∧
      ∀ a x, eval (e.symm (a,x)) E.F = dot a (fun i ↦ eval (back x) (Q i)) + eval x G := by
  classical
  let K := Alg k
  let ι := algebraMap k K
  have ext0 {m : ℕ} : extendVec ι (0:Vec k m) = 0 := by ext; simp [extendVec]
  have inverse (a : Vec k 3) (x : Vec k 5) :
      R.symm (extendVec ι a,extendVec ι x) = extendVec ι (e.symm (a,x)) := by
    apply R.injective
    rw [R.apply_symm_apply,over,e.apply_symm_apply]
  let L := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 3) (Vec k 5))
  let M := R.symm.toLinearMap.comp (LinearMap.inr K (Vec K 3) (Vec K 5))
  let T := L.comp (flagTail k)
  let N := M.comp (flagTail K)
  let A := R.symm.toLinearMap.comp (LinearMap.inl K (Vec K 3) (Vec K 5))
  let π := ((LinearMap.snd K (Vec K 3) (Vec K 2)).comp (splitEndpointCoordinates K 3 2).toLinearMap).comp
    ((LinearMap.snd K (Vec K 3) (Vec K 5)).comp R.toLinearMap)
  have sectionN (z : Vec K 2) : π (N z) = z := by
    change back (R (R.symm (0,Fin.append (0:Vec K 3) z))).2 = _
    rw [R.apply_symm_apply]
    exact funext fun i ↦ Fin.append_right .. 
  have LOver (x : Vec k 5) : M (extendVec ι x) = extendVec ι (L x) := by
    change R.symm (0,extendVec ι x) = extendVec ι (e.symm (0,x))
    simpa only [ext0] using inverse 0 x
  have TOver (z : Vec k 2) : N (extendVec ι z) = extendVec ι (T z) := by
    change M (flagTail K (extendVec ι z)) = _
    rw [extendFlagTail,LOver]
    rfl
  let u (i : Fin 3) := e.symm (Pi.single i 1,0)
  let Q (i : Fin 3) := linearPullback T (polar E.F (u i))
  let G := linearPullback L E.F
  have hom : E.F.IsHomogeneous 3 := IsHomogeneous.of_map ι.injective (endpoint_geometricHomogeneous E)
  have qhom (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (cubicPolar_homogeneous hom _)
  have slopes (z : Vec K 2) (i : Fin 3) :
      eval z (geometric (Q i)) = endpointFreeSlope E (N z) (A (Pi.single i 1)) := by
    have ui : extendVec ι (u i) = A (Pi.single i 1) := by
      change extendVec ι (e.symm (Pi.single i 1,0)) = R.symm (Pi.single i 1,0)
      simpa only [extendAxis,ext0] using (inverse (Pi.single i 1) 0).symm
    rw [show Q i = _ from rfl,geometricPullback_value T N TOver,extendPolar,ui]
    exact endpointFreeSlope_polar E _ (endpointGaloisCore_free E (core _)) _
  have allSlopes (w : Vec K 8) (a : Vec K 3) :
      endpointFreeSlope E w (A a) = dot a (fun i ↦ eval (π w) (geometric (Q i))) := by
    let z := π w
    have mem : w-N z ∈ endpointGaloisHull E := (hull _).1 (show π (w-N z) = 0 by rw [map_sub,sectionN,sub_self])
    have eq := endpointCoreSlope_invariant E two _ (core a) _ mem (N z)
    rw [show N z+(w-N z) = w by abel] at eq
    change endpointFreeSlope E w (A a) = endpointFreeSlope E (N z) (A a) at eq
    rw [eq]
    exact (dualCoordinates ((endpointFreeSlope E (N z)).comp A) a).trans
      (congrArg (dot a) (funext fun i ↦ (slopes z i).symm))
  have independent : LinearIndependent k Q := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel i
    let a := extendVec ι c
    have vanish (z : Vec K 2) : dot a (fun j ↦ eval z (geometric (Q j))) = 0 := by
      have h := congrArg (fun P : Poly k 2 ↦ eval z (geometric P)) rel
      simpa [geometric,smul_eq_C_mul,a,dot,extendVec] using h
    have eqA := endpointFreeSlopes_separate E indep (A a) (endpointGaloisCore_free E (core a))
      (fun w ↦ (allSlopes w a).trans (vanish _))
    have za : a = 0 := congrArg Prod.fst (R.symm.injective (eqA.trans R.symm.map_zero.symm))
    exact (map_eq_zero ι).mp (congrFun za i)
  have model (a : Vec K 3) (x : Vec K 5) : eval (R.symm (a,x)) (geometric E.F) =
      dot a (fun i ↦ eval (back x) (geometric (Q i))) + eval x (geometric G) := by
    have add : M x + A a = R.symm (a,x) := by
      change R.symm (0,x)+R.symm (a,0) = _
      rw [←map_add]; simp
    have tail : π (M x) = back x := by
      change back (R (R.symm (0,x))).2 = _; rw [R.apply_symm_apply]
    have eq := endpointFreeSlope_eq E (A a) (endpointGaloisCore_free E (core a)) (M x)
    rw [add,allSlopes,tail] at eq
    rw [show G = _ from rfl,geometricPullback_value L M LOver]
    linear_combination eq
  have top : freezeTrailing (m := 3) (0 : Vec k 2) G ≠ 0 := by
    intro zero
    apply proper
    intro w hw
    let x := (R w).2
    have last : back x = (0:Vec K 2) := (hull w).2 hw
    have qzero i : eval (0:Vec K 2) (geometric (Q i)) = 0 := by
      rw [eval_zero]
      exact ((qhom i).map ι).coeff_eq_zero (d := 0) (by simp)
    have gz : eval x (geometric G) = 0 := by
      have eq := congrArg (fun P : Poly K 3 ↦ eval (front x) P) (extendFreezeZero (m := 3) (s := 2) G)
      rw [zero,show geometric (0:Poly k 3) = 0 from map_zero _,map_zero,eval_freezeTrailing,
        ←last,show Fin.append (front (m := 3) x) (back (m := 3) x) = x from Fin.append_castAdd_natAdd] at eq
      exact eq.symm
    have eq := model (R w).1 x
    change eval (R.symm (R w)) (geometric E.F) = _ at eq
    simpa only [R.symm_apply_apply,last,qzero,gz,dot,mul_zero,Finset.sum_const_zero,add_zero] using eq
  refine ⟨Q,G,qhom,independent,homogeneous_linearPullback L hom,top,?_⟩
  intro a x
  apply ι.injective
  have eq := model (extendVec ι a) (extendVec ι x)
  have embedEval {m : ℕ} (v : Vec k m) (P : Poly k m) :
      eval (extendVec ι v) (geometric P) = ι (eval v P) := (MvPolynomial.map_eval ι v P).symm
  rw [inverse,embedEval,embedEval] at eq
  rw [eq,map_add,show ι (dot a (fun i ↦ eval (back x) (Q i))) = _ from ι.map_dotProduct ..]
  apply congrArg (· + ι (eval x G))
  exact congrArg (dot (extendVec ι a)) (funext fun i ↦ embedEval (back x) (Q i))

end DimensionGrowth
