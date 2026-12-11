/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointQuadraticBlock
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpointCodimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! The rational model with five ternary outputs and a binary quadratic
block. The regular block is evaluated over the ground field of the
original sum. In the degenerate block both dual equations remain. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

structure SixPolarBinaryModel (k : Type) [Field k] where
  ternary : NormalForms k 3 5
  factor : Vec k 3 →ₗ[k] k
  matrix : Mat k 2
  symmetric : matrix.IsSymm
  nonsingular : IsUnit matrix
  mixed : Fin 2 → Poly k 3
  homogeneous : ∀ i,(mixed i).IsHomogeneous 2

namespace SixPolarBinaryModel

variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

def linearTerm (x : Vec k 3) : Vec k 2 := fun i ↦ eval x (M.mixed i)

def tailValue (w : Vec k 2) (x : Vec k 3) : k :=
  M.factor x*quad M.matrix w+dot (M.linearTerm x) w+eval x M.ternary.residual

def coefficient (p : Vec k 3) (z : Vec k (3+2)) : k :=
  back z 0*M.factor (front z)+back z 1*M.factor (front z+p)

def binaryFrequency (h v : Vec k 2) (p : Vec k 3) (z : Vec k (3+2)) : Vec k 2 :=
  let x := front z
  back z 0 • M.linearTerm x+back z 1 • (M.linearTerm (x+p)+(2*M.factor (x+p)) • (M.matrix *ᵥ h))+v

def constantPhase (d : Vec k 5) (h : Vec k 2) (p l : Vec k 3) (z : Vec k (3+2)) : k :=
  let x := front z
  back z 0*eval x M.ternary.residual+
    back z 1*(dot d (M.ternary.mapValue (x+p))+M.tailValue h (x+p))+dot l x

def slice [Fintype k] (ψ : AddChar k ℂ) (d : Vec k 5) (h v : Vec k 2) (p l : Vec k 3) (z : Vec k (3+2)) : ℂ :=
  let x := front z
  ∑ w : Vec k 2,ψ (back z 0*M.tailValue w x+
    back z 1*(dot d (M.ternary.mapValue (x+p))+M.tailValue (w+h) (x+p))+dot v w+dot l x)

/-- Completing the entire binary block keeps its original translation
and its two-dimensional covector. -/
theorem slice_gauss [Fintype k] (ψ : AddChar k ℂ) (d : Vec k 5) (h v : Vec k 2) (p l : Vec k 3)
    (z : Vec k (3+2)) :
    M.slice ψ d h v p l z=ψ (M.constantPhase d h p l z)*phaseSum ψ Set.univ
      (fun w ↦ M.coefficient p z*quad M.matrix w+dot (M.binaryFrequency h v p z) w) := by
  classical
  let x := front z
  let b := back z 0
  let r := back z 1
  unfold slice phaseSum
  simp only [Set.mem_univ,ite_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [←ψ.map_add_eq_mul]
  apply congrArg ψ
  have quadratic : quad M.matrix (w+h)=quad M.matrix w+quad M.matrix h+2*dot (M.matrix *ᵥ h) w := by
    have eq := quadratic_difference M.matrix M.symmetric (0 : Vec k 2) h w
    change quad M.matrix (h+w)+(0:Vec k 2) ⬝ᵥ (h+w)-(quad M.matrix w+(0:Vec k 2) ⬝ᵥ w)=
      quad M.matrix h+(0:Vec k 2) ⬝ᵥ h+((2:k) • (M.matrix *ᵥ h)) ⬝ᵥ w at eq
    simp only [zero_dotProduct,add_zero,smul_dotProduct,smul_eq_mul] at eq
    rw [add_comm w h]
    change _=quad M.matrix w+quad M.matrix h+2*(M.matrix *ᵥ h) ⬝ᵥ w
    linear_combination eq
  have mixed : dot (M.linearTerm (x+p)) (w+h)=dot (M.linearTerm (x+p)) w+dot (M.linearTerm (x+p)) h :=
    dotProduct_add .. 
  have freq : dot (M.binaryFrequency h v p z) w=
      b*dot (M.linearTerm x) w+r*(dot (M.linearTerm (x+p)) w+(2*M.factor (x+p))*dot (M.matrix *ᵥ h) w)+dot v w := by
    change _ ⬝ᵥ w=_
    dsimp only [binaryFrequency]
    rw [add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,add_dotProduct,smul_dotProduct];rfl
  change b*M.tailValue w x+r*(dot d (M.ternary.mapValue (x+p))+M.tailValue (w+h) (x+p))+dot v w+dot l x=
    M.constantPhase d h p l z+(M.coefficient p z*quad M.matrix w+dot (M.binaryFrequency h v p z) w)
  rw [freq]
  dsimp only [constantPhase,coefficient,tailValue]
  rw [quadratic,mixed]
  dsimp only [b,r,x];ring

/-- A nonzero binary coefficient costs exactly q regardless of the
Witt class of the quadratic form in two variables. -/
theorem regularSlice_norm [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (d : Vec k 5) (h v : Vec k 2) (p l : Vec k 3) (z : Vec k (3+2)) (reg : M.coefficient p z≠0) :
    ‖M.slice ψ d h v p l z‖=residueSize k := by
  rw [M.slice_gauss,norm_mul,AddChar.norm_apply,one_mul]
  have eq := nonsingularScaledQuadratic_norm ψ nt odd M.matrix M.symmetric M.nonsingular
    (M.coefficient p z) reg (M.binaryFrequency h v p z)
  simpa using eq

/-- At coefficient zero the binary sum is supported on the vanishing
of both original covector components and retains the original phase. -/
theorem zeroSlice_exact [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (d : Vec k 5) (h v : Vec k 2) (p l : Vec k 3) (z : Vec k (3+2)) (zero : M.coefficient p z=0) :
    M.slice ψ d h v p l z=
      if M.binaryFrequency h v p z=0 then (Fintype.card k:ℂ)^2*ψ (M.constantPhase d h p l z) else 0 := by
  classical
  rw [M.slice_gauss,zero]
  simp only [phaseSum,Set.mem_univ,ite_true,zero_mul,zero_add,sum_char_dot ψ nt]
  split_ifs <;> ring

def regularTransform [Fintype k] (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) : ℂ :=
  (Fintype.card k:ℂ)^3*∑ z∈(Set.toFinite (twoEndpointFiber M.ternary p v)).toFinset,
    if M.coefficient p z≠0 then M.slice ψ d h w p l z else 0

def zeroTransform [Fintype k] (ψ : AddChar k ℂ) (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) : ℂ :=
  (Fintype.card k:ℂ)^5*∑ z∈(Set.toFinite (twoEndpointFiber M.ternary p v)).toFinset,
    if M.coefficient p z=0 ∧ M.binaryFrequency h w p z=0 then ψ (M.constantPhase d h p l z) else 0

/-- On the actual five-output ternary incidence the regular and
zero-rank terms add exactly, with both endpoint restrictions in both
summands. -/
theorem coreTrace_split [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (p l : Vec k 3) (v d : Vec k 5)
    (h w : Vec k 2) : (Fintype.card k:ℂ)^3*∑ z∈(Set.toFinite (twoEndpointFiber M.ternary p v)).toFinset,
      M.slice ψ d h w p l z = M.regularTransform ψ p l v d h w+M.zeroTransform ψ p l v d h w := by
  classical
  unfold regularTransform zeroTransform
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases ze : M.coefficient p z=0
  · rw [M.zeroSlice_exact ψ nt d h w p l z ze];simp only [ze,ne_self_iff_false,ite_false,true_and,mul_zero,zero_add]
    split_ifs <;> ring
  · simp [ze]

private theorem geometricFibre (p : Vec k 3) (v : Vec k 5) :
    let ι := algebraMap k (Alg k)
    twoEndpointFiber M.ternary p v=
      {z | geomGrid (twoEndpointFiber M.ternary.geometricModel (extendVec ι p) (extendVec ι v)) z} := by
  intro ι
  have out (x) : M.ternary.geometricModel.mapValue (extendVec ι x)=extendVec ι (M.ternary.mapValue x) :=
    funext fun i ↦ (MvPolynomial.map_eval ι x (M.ternary.outputs i)).symm
  ext z
  have plus : extendVec ι (front z+p)=front (extendVec ι z)+extendVec ι p := by ext;simp [extendVec,front]
  have first : front (extendVec ι z)=extendVec ι (front (n:=2) z) := rfl
  have nz (x : Vec k 5) : extendVec ι x≠0 ↔ x≠0 := by simp [extendVec,funext_iff]
  have both (x y : Vec k 5) (b r : k) :
      ι b • extendVec ι x+ι r • extendVec ι y= -extendVec ι v ↔ b • x+r • y= -v := by
    simp only [funext_iff,extendVec,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul,←map_mul,←map_add,←map_neg,
      ι.injective.eq_iff]
  change (_*_ * (_+_)≠0 ∧ _≠0 ∧ _≠0 ∧ _) ↔
    ι (back z 0)*ι (back z 1)*(ι (back z 0)+ι (back z 1))≠0 ∧
      M.ternary.geometricModel.mapValue (front (extendVec ι z))≠0 ∧
      M.ternary.geometricModel.mapValue (front (extendVec ι z)+extendVec ι p)≠0 ∧ _
  rw [←plus,first,out,out]
  have sc (i : Fin 2) : back (m:=3) (extendVec (algebraMap k (Alg k)) z) i=ι (back z i) := rfl
  simp only [←map_add,←map_mul,map_ne_zero,nz,sc,both]

/-- Uniform norm bound for the regular binary part before choosing the
field or the cubic model. The fibre dimension is that of the underlying
five ternary outputs. -/
theorem regularTransform_dimension (e : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (M : SixPolarBinaryModel k) (ψ : AddChar k ℂ),
      ψ≠1 → ringChar k≠2 → ∀ (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2),
      let ι := algebraMap k (Alg k)
      dimAtMost (twoEndpointFiber M.ternary.geometricModel (extendVec ι p) (extendVec ι v)) e →
      ‖M.regularTransform ψ p l v d h w‖≤C*residueSize k^(4+e) := by
  classical
  obtain ⟨b,fam⟩ := twoEndpointFamily_complexity 3 5
  obtain ⟨C,count⟩ := finiteFieldConstructible_count b (3+2)
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro k _ _ M ψ nt odd p l v d h w ι dim
  let N := M.ternary.geometricModel
  let X := twoEndpointFiber N (extendVec ι p) (extendVec ι v)
  let S := twoEndpointFiber M.ternary p v
  let u := Fin.append (extendVec ι p) (extendVec ι v)
  have cx : complexity X b := by
    have generic := (fam _ N).fibre u
    change complexity {x | Fin.append u x∈twoEndpointFamily N} b at generic
    convert generic using 1
    ext x
    change x∈twoEndpointFiber N _ _ ↔ back (Fin.append u x)∈twoEndpointFiber N (front (front (Fin.append u x))) (back (front (Fin.append u x)))
    rw [show front (Fin.append u x)=u from funext (Fin.append_left u x),
      show back (Fin.append u x)=x from funext (Fin.append_right u x),
      show front u=extendVec ι p from funext (Fin.append_left _ _),
      show back u=extendVec ι v from funext (Fin.append_right _ _)]
  have card : (S.ncard:ℝ)≤C*residueSize k^e := by
    rw [show S={z | geomGrid X z} from M.geometricFibre p v]
    exact (count k X e cx dim).2
  let q := residueSize k
  have qpos : 0≤q := Nat.cast_nonneg _
  have sum : ‖∑ z∈(Set.toFinite S).toFinset,if M.coefficient p z≠0 then M.slice ψ d h w p l z else 0‖≤S.ncard*q := by
    apply (norm_sum_le ..).trans
    have each (z : Vec k (3+2)) : ‖if M.coefficient p z≠0 then M.slice ψ d h w p l z else 0‖≤q := by
      by_cases reg : M.coefficient p z≠0
      · rw [ite_eq_left reg];exact (M.regularSlice_norm ψ nt odd d h w p l z reg).le
      · simpa only [ite_eq_right reg,norm_zero] using qpos
    apply (Finset.sum_le_sum (fun z _ ↦ each z)).trans_eq
    rw [Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card S]
  rw [regularTransform,norm_mul,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left sum (pow_nonneg qpos 3)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right card qpos) (pow_nonneg qpos 3)).trans
  calc q^3*(C*q^e*q)=C*q^(4+e) := by rw [pow_add];ring
       _≤_ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qpos _)

end SixPolarBinaryModel
end DimensionGrowth
