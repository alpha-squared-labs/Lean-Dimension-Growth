/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalDomain
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalDomain
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollUniversalQuadrics
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoGeometricRows
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters

/-! Freeze the four quadratic matrices and the geometric section of the
original mask. The resulting phase is exactly the one used by the original
finite-field endpoint transform. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
open Universal
open SingleLineRankOneQuadric (maskParameters frameRead frameRead_parameters)
variable {k : Type} [Field k]

def retainedDomain (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4) (z : Vec (Alg k) 8) : Set (Vec (Alg k) 6) :=
  {q∈twoEndpointFiber M (front (n:=4) z) (back (m:=4) z) | front (n:=2) q∈E.normalOpen ∧
    front (n:=2) q+front (n:=4) z∈E.normalOpen}

def originalPhase (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4) (z w : Vec (Alg k) 8) : Phase k 0 6 where
  domain _ := retainedDomain M E z
  value _ q := eval (Fin.append z q) (twoEndpointResidualPolynomial M)+dot w (segreEndpointCoefficients M (front (n:=4) z) q)

private theorem frozen (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4) (c : Vec (Alg k) 64)
    (read : ∀ x,quadraticRead c x=M.mapValue x) (z : Vec (Alg k) 8) :
    let C := Fin.append c (maskParameters E)
    let Z := Fin.append C z
    (template E.openSet).domain Z=retainedDomain M E z ∧
    (∀ q,(template E.openSet).D Z q=segreEndpointCoefficients M (front (n:=4) z) q) := by
  intro C Z
  have cZ : coeff Z=c := by
    change front (n:=32) (front (n:=8) (Fin.append (Fin.append c (maskParameters E)) z))=c
    rw [show front (n:=8) (Fin.append (Fin.append c (maskParameters E)) z)=Fin.append c (maskParameters E) from funext (Fin.append_left (Fin.append c (maskParameters E)) z)]
    exact funext (Fin.append_left c (maskParameters E))
  have fZ : frame Z=maskParameters E := by
    change back (m:=64) (front (n:=8) (Fin.append C z))=_
    rw [show front (n:=8) (Fin.append C z)=C from funext (Fin.append_left C z)]
    exact funext (Fin.append_right c (maskParameters E))
  have dZ : disp Z=front (n:=4) z := by change front (n:=4) (back (m:=coeffCount) (Fin.append C z))=_;rw [show back (m:=coeffCount) (Fin.append C z)=z from funext (Fin.append_right C z)]
  have vZ : freq Z=back (m:=4) z := by change back (m:=4) (n:=4) (back (m:=coeffCount) (n:=8) (Fin.append C z))=_;rw [show back (m:=coeffCount) (Fin.append C z)=z from funext (Fin.append_right C z)]
  have m (s) (q : Vec (Alg k) 6) : maskRead s Z q∈E.openSet ↔ Universal.norm s Z q∈E.normalOpen := by
    change frameRead (frame Z) _∈E.openSet ↔ _
    rw [fZ,frameRead_parameters,E.open_eq,E.frame.apply_symm_apply]
  have val (s) (q : Vec (Alg k) 6) : value s Z q=M.mapValue (Universal.norm s Z q) := by rw [value,cZ,read]
  constructor
  · ext q
    change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    simp only [relation,val,m,Universal.norm,dZ,vZ,Bool.false_eq_true,ite_false,ite_true,add_zero,add_eq_zero_iff_eq_neg,twoEndpointFiber,Set.mem_ofPred_eq,Universal.scalars]
    tauto
  intro q
  rw [template_D,frequency,val,Universal.norm,dZ]
  rfl

private theorem frozen_phase (M : NormalForms (Alg k) 4 4) (E : Endpoint k 8 4 4) (c : Vec (Alg k) 64)
    (read : ∀ x,quadraticRead c x=M.mapValue x) (z w : Vec (Alg k) 8) :
    let C := Fin.append c (maskParameters E)
    (template E.openSet).geometricTwist (rename (Twists.dropCoefficients coeffCount 8 6) (twoEndpointResidualPolynomial M))
      (Fin.append C z) w=originalPhase M E z w := by
  intro C
  unfold Twists.geometricTwist originalPhase
  rw [Phase.mk.injEq]
  exact ⟨funext fun _ ↦ (frozen M E c read z).1,funext fun _ ↦ funext fun q ↦ by
    rw [eval_rename,Twists.dropCoefficients_read,(frozen M E c read z).2],rfl⟩

theorem reduced_eq_originalPhase {k : Type} [Field k] (E : Endpoint k 8 4 4)
    (ind : LinearIndependent (Alg k) E.H)
    (mask : ∀ x∈E.normalOpen,(endpointNormalForms E ind).mapValue x≠0) (h l : Vec k 8) :
    let j := algebraMap k (Alg k)
    let u := E.frame (extendVec j h)
    let v := normalCovector E.frame (extendVec j l)
    let w := tangentCovector E.frame (extendVec j l)
    E.reduced h l true = originalPhase (endpointNormalForms E ind) E
      (Fin.append u.2 v) (Fin.append u.1 w) := by
  intro j u v w
  let z := Fin.append u.2 v
  let M := endpointNormalForms E ind
  have p : front (n:=4) z=u.2 := funext (Fin.append_left u.2 v)
  have freq : back (m:=4) z=v := funext (Fin.append_right u.2 v)
  have domain : (E.reduced h l true).domain 0=retainedDomain M E z := by
    ext q
    change _ ↔ q ∈ twoEndpointFiber M (front z) (back z) ∧ front q∈E.normalOpen ∧ front q+front z∈E.normalOpen
    rw [p,freq]
    constructor
    · intro mem
      obtain ⟨sc,left,right,rel⟩ := (pairedEndpoint_reduced_mem E h l q).mp mem
      have inc : _+_+v=0 := rel
      exact ⟨⟨by simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using sc,
        mask _ left,mask _ right,add_eq_zero_iff_eq_neg.mp inc⟩,left,right⟩
    · rintro ⟨inc,left,right⟩
      apply (pairedEndpoint_reduced_mem E h l q).mpr
      refine ⟨by simpa only [scalars,ite_true,mul_ne_zero_iff,and_assoc] using inc.1,
        left,right,?_⟩
      unfold pairedEndpointCoefficient
      exact add_eq_zero_iff_eq_neg.mpr inc.2.2.2
  have same (q) : (E.reduced h l true).value 0 q =
      (originalPhase M E z (Fin.append u.1 w)).value 0 q := by
    have residual := twoEndpointResidualPolynomial_eval (RingHom.id (Alg k)) M z q
    simp only [MvPolynomial.map_id,p] at residual
    change _ = eval (Fin.append z q) (twoEndpointResidualPolynomial M) + dot (Fin.append u.1 w) (segreEndpointCoefficients M (front (n:=4) z) q)
    rw [residual,p]
    have split (a b c d : Vec (Alg k) 4) : dot (Fin.append a b) (Fin.append c d)=dot a c+dot b d := by
      rw [dot,Fin.sum_univ_add (a:=4) (b:=4)]
      simp [dot,-Fin.natAdd_eq_addNat]
    change _ = _ + dot (Fin.append u.1 w) (Fin.append (back q 1 • M.mapValue (front q+u.2)) (front q))
    rw [split]
    change _ + _ + back q 1*dot u.1 (fun i ↦ eval (front q+u.2) (E.H i)) +
      dot (extendVec j l) (E.frame.symm (0,front q)) = _
    rw [endpoint_dualFrame]
    have scale : dot u.1 (back q 1 • M.mapValue (front q+u.2))=back q 1 * dot u.1 (M.mapValue (front q+u.2)) := dotProduct_smul ..
    rw [scale]
    change _ + _ + _ + (v ⬝ᵥ 0 + w ⬝ᵥ front q) = _
    rw [dotProduct_zero,zero_add]
    dsimp only [M,endpointNormalForms,NormalForms.mapValue,u,j,w]
    rw [add_assoc]
    rfl
  unfold Endpoint.reduced originalPhase
  rw [Phase.mk.injEq]
  exact ⟨funext fun _ ↦ domain,funext fun _ ↦ funext same,rfl⟩

end DimensionGrowth.SingleLineCubicScroll
