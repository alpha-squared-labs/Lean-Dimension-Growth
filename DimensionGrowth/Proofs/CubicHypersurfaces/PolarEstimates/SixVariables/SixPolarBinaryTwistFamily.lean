/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryTwistDomain
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryTwistDegrees
import all DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryGauss
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! Bounded complexity and the original residue-field trace of the
singular binary twist family. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

theorem binaryTwists_joint_complexity :
    ∃ b,∀ (k : Type) [Field k] (M : SixPolarBinaryModel k),complexity (joint M.binaryTwists.domain) b := by
  classical
  obtain ⟨a,base⟩ := twoEndpointFamily_complexity 3 5
  refine ⟨(17+a)+21+(17+a)*21,?_⟩
  intro k _ M
  let K := Alg k
  let take : Fin (8+5) → Fin (12+5) := Fin.addCases (fun i ↦ (i.castAdd 4).castAdd 5) (Fin.natAdd 12)
  let L := LinearMap.funLeft K K take
  let cut : Chart K 17 := ⟨geometric M.twistPolynomials.coefficient :: List.ofFn (fun i ↦ geometric (M.twistPolynomials.frequency i)),[]⟩
  let S := L ⁻¹' twoEndpointFamily M.ternary.geometricModel
  have bd : cut.bounded 3 := by
    refine ⟨by simp [cut],?_⟩
    intro Q mem
    simp only [cut,List.append_nil,List.mem_cons,List.mem_ofFn] at mem
    have deg := M.twistPolynomials_degrees
    have cmp (Q : Poly k 17) : (geometric Q).totalDegree≤Q.totalDegree := by simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective,le_refl]
    rcases mem with rfl|⟨i,rfl⟩
    · exact (cmp _).trans (deg.1.trans (by decide))
    · exact (cmp _).trans (deg.2.1 i)
  have read (s : Vec K 12) (z : Vec K 5) : L (Fin.append s z)=Fin.append (front (m:=8) (n:=4) s) z := by
    funext i
    cases i using Fin.addCases (m:=8) (n:=5) <;> simp [L,take,front,-Fin.natAdd_eq_addNat]
  have split (b : Vec K 17) : Fin.append (front (m:=12) (n:=5) b) (back (m:=12) (n:=5) b)=b := Fin.append_castAdd_natAdd
  have region : joint M.binaryTwists.domain=S∩cut.carrier := by
    ext b
    rw [←split b]
    generalize front (m:=12) (n:=5) b=s
    generalize back (m:=12) (n:=5) b=z
    have left {m n} (a : Vec K m) (b : Vec K n) : front (Fin.append a b)=a := funext (Fin.append_left a b)
    have right {m n} (a : Vec K m) (b : Vec K n) : back (Fin.append a b)=b := funext (Fin.append_right a b)
    change back (Fin.append s z)∈M.binaryTwists.domain (front (Fin.append s z)) ↔
      L (Fin.append s z)∈twoEndpointFamily M.ternary.geometricModel ∧ Fin.append s z∈cut.carrier
    rw [left,right,read]
    have ep (a : Vec K (3+5)) : Fin.append a z∈twoEndpointFamily M.ternary.geometricModel ↔
        z∈twoEndpointFiber M.ternary.geometricModel (front a) (back a) := by
      exact joint_append_mem (fun y : Vec K (3+5) ↦ twoEndpointFiber M.ternary.geometricModel (front y) (back y)) a z
    rw [ep]
    induction s using joinedBase_induction with
    | all p v h w =>
      have mem := M.binaryTwists_mem p v h w z
      dsimp only at mem
      rw [mem]
      simp only [joinedBase,left,right,cut,Chart.carrier,List.forall_mem_cons,List.forall_mem_ofFn_iff,
        List.not_mem_nil,false_implies,implies_true,and_true]
      rfl
  rw [region]
  exact (complexity_linearPullback L (base K M.ternary.geometricModel)).inter (Chart.complexity_carrier bd)

theorem binaryTwists_size :
    ∃ B,∀ (k : Type) [Field k] (M : SixPolarBinaryModel k),M.binaryTwists.size B := by
  obtain ⟨b,bounded⟩ := binaryTwists_joint_complexity
  obtain ⟨B,fam⟩ := polynomialTwists_size 12 5 8 b 4
  refine ⟨B,fun k _ M ↦ ?_⟩
  have deg := M.twistPolynomials_degrees
  exact fam k M.binaryTwists rfl (bounded k M) deg.2.2.1 (fun i ↦ (deg.2.2.2 i).trans (by decide)) M.binaryTwists_stable

theorem binaryTwists_rationalDomain [Fintype k] (p : Vec k 3) (v : Vec k 5) (h w : Vec k 2) :
    {z | geomGrid (M.binaryTwists.domain (extendVec (algebraMap k (Alg k)) (joinedBase p v h w))) z}=M.singularDomain p v h w := by
  let ι := algebraMap k (Alg k)
  let s := joinedBase p v h w
  have joined : extendVec ι s=joinedBase (extendVec ι p) (extendVec ι v) (extendVec ι h) (extendVec ι w) := by
    simp only [s,joinedBase,mapAppend]
  ext z
  change extendVec ι z∈M.binaryTwists.domain (extendVec ι s) ↔ _
  have mem := M.binaryTwists_mem (extendVec ι p) (extendVec ι v) (extendVec ι h) (extendVec ι w) (extendVec ι z)
  dsimp only at mem
  rw [←joined,←mapAppend] at mem
  rw [mem]
  have evalg (Q : Poly k 17) : eval (extendVec ι (Fin.append s z)) (geometric Q)=ι (eval (Fin.append s z) Q) :=
    (MvPolynomial.map_eval ι _ _).symm
  have read := (M.twistPolynomials_eval (RingHom.id k) s z).trans (M.twistValues_ground p v h w z)
  have coef : eval (Fin.append s z) M.twistPolynomials.coefficient=M.coefficient p z := congrArg TwistValues.coefficient read
  have freq (i) : eval (Fin.append s z) (M.twistPolynomials.frequency i)=M.binaryFrequency h w p z i :=
    congrFun (congrArg TwistValues.frequency read) i
  have ep := Set.ext_iff.mp (M.geometricFibre p v) z
  change z∈twoEndpointFiber M.ternary p v ↔ extendVec ι z∈twoEndpointFiber M.ternary.geometricModel _ _ at ep
  change z∈twoEndpointFiber M.ternary p v ↔ extendVec ι z∈twoEndpointFiber M.ternary.geometricModel (extendVec ι p) (extendVec ι v) at ep
  simp only [evalg,map_eq_zero,coef,freq,←ep,singularDomain,Set.mem_ofPred_eq,funext_iff,Pi.zero_apply]

theorem zeroTransform_extensionSum [Fintype k] (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) :
    M.zeroTransform ψ p l v d h w=(Fintype.card k:ℂ)^5*extensionSum M.binaryTwists.family
      (Algebra.ofId k (Alg k)) ψ (Fin.append (joinedBase p v h w) (Fin.append d l)) := by
  rw [M.zeroTransform_phaseSum,polynomialTwists_trace M.binaryTwists rfl,M.binaryTwists_rationalDomain]
  apply congrArg ((Fintype.card k:ℂ)^5*·)
  apply congrArg (phaseSum ψ _)
  funext z
  let s := joinedBase p v h w
  have vals := (M.twistPolynomials_eval (RingHom.id k) s z).trans (M.twistValues_ground p v h w z)
  have ph : eval (Fin.append s z) M.binaryTwists.phase=M.constantPhase 0 h p 0 z := congrArg TwistValues.phase vals
  have out : (fun i ↦ eval (Fin.append s z) (M.binaryTwists.outputs i))=
      Fin.append (back z 1 • M.ternary.mapValue (front z+p)) (front z) := congrArg TwistValues.outputs vals
  rw [ph,out,M.singularTwist_phase]
  have cat (a b : Vec k 5) (x y : Vec k 3) : dot (Fin.append a x) (Fin.append b y)=dot a b+dot x y := by
    simp only [dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  rw [cat,add_assoc]

end DimensionGrowth.SixPolarBinaryModel
