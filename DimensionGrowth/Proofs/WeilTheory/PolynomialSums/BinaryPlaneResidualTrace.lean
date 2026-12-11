/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryPlaneResidualWeil
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Exact original-field trace on a descended plane whose restricted
cubic is binary and independent of the remaining free coordinates. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.RationalPlaneZeroCentre
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ}
variable [NeZero (2:k)] [NeZero (3:k)]

def binaryScalars (e : Vec k n ≃ₗ[k] (Vec k (f+2) × Vec k t)) (F : Poly k n) (h l : Vec k n) : Finset k :=
  Finset.univ.filter fun U : k ↦ U≠0 ∧ front (m:=f) (n:=2) (normalCovector e (l+U • gradientAt F h))=0

def binaryTrace (e : Vec k n ≃ₗ[k] (Vec k (f+2) × Vec k t)) (F : Poly k n) (h l : Vec k n)
    (P : Poly k 2) (ψ : AddChar k ℂ) (U ρ : k) : ℂ :=
  ∑ z : Vec k 2,ψ ((U/(ρ*(1-ρ)))*eval z P+dot (back (m:=f) (n:=2) (normalCovector e (l+U • gradientAt F h))) z+
    (U*eval h F-ρ*(dot l h+2*U*eval h F)))

private theorem binary_slice (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k (f+2) × Vec k t)) (P : Poly k 2)
    (onPlane : ∀ a,eval (e.symm (a,0)) F=eval (back (m:=f) (n:=2) a) P)
    (h l : Vec k n) (outside : (e h).2≠0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (U ρ : k) (nu : U≠0) (n0 : ρ≠0) (n1 : ρ≠1) :
    let b := U/ρ
    let r := U/(1-ρ)
    phaseSum ψ {x | appendMask {z | (e z).2≠0} h x ∧ (e (x+ρ • h)).2=0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot l x)=
      (if front (m:=f) (n:=2) (normalCovector e (l+U • gradientAt F h))=0 then (Fintype.card k:ℂ)^f else 0)*
        binaryTrace e F h l P ψ U ρ := by
  intro b r
  let σ := U/(ρ*(1-ρ))
  have nr : 1-ρ≠0 := sub_ne_zero.mpr n1.symm
  have hb : b=(1-ρ)*σ := by dsimp [b,σ];field_simp
  have hr : r=ρ*σ := by dsimp [r,σ];field_simp
  have wu : σ*ρ*(1-ρ)=U := by dsimp [σ];field_simp
  have shifted (x : Vec k n) : x-ρ • h+h=x+(1-ρ) • h := by rw [sub_smul,one_smul];abel
  have test (x : Vec k n) : (appendMask {z | (e z).2≠0} h (x-ρ • h) ∧ (e (x-ρ • h+ρ • h)).2=0) ↔ (e x).2=0 := by
    rw [sub_add_cancel]
    refine ⟨And.right,fun hit ↦ ⟨?_,hit⟩⟩
    have first : (e (x-ρ • h)).2= -(ρ • (e h).2) := by rw [map_sub,map_smul];change (e x).2-_= _;rw [hit,zero_sub];rfl
    have second : (e (x-ρ • h+h)).2=(1-ρ) • (e h).2 := by rw [shifted,map_add,map_smul];change (e x).2+_= _;rw [hit,zero_add];rfl
    change (e (x-ρ • h)).2≠0 ∧ (e (x-ρ • h+h)).2≠0
    rw [first,second]
    exact ⟨neg_ne_zero.mpr (smul_ne_zero n0 outside),smul_ne_zero nr outside⟩
  let L := l+U • gradientAt F h
  let c := U*eval h F-ρ*(dot l h+2*U*eval h F)
  let g (T : Vec k n) := σ*eval T F+dot L T+c
  have translated : phaseSum ψ {x | appendMask {z | (e z).2≠0} h x ∧ (e (x+ρ • h)).2=0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot l x)=phaseSum ψ {T | (e T).2=0} g := by
    unfold phaseSum
    conv_lhs => rw [←Equiv.sum_comp (Equiv.subRight (ρ • h))]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Equiv.subRight_apply,Set.mem_ofPred_eq,test]
    split_ifs with hit
    · rw [shifted,hb,hr,cubicRegularPair_centre hom x h l σ ρ,wu]
      congr 1
      dsimp only [g,L,c];ring
    · rfl
  rw [translated]
  unfold phaseSum
  rw [←e.symm.toEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [LinearEquiv.coe_toEquiv,e.apply_symm_apply,Set.mem_ofPred_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  let frame := splitEndpointCoordinates k f 2
  rw [←frame.symm.toEquiv.sum_comp,Fintype.sum_prod_type]
  let w := normalCovector e L
  have value (v : Vec k f) (z : Vec k 2) : g (e.symm (Fin.append v z,0)) =
      dot (front (m:=f) (n:=2) w) v + (σ*eval z P+dot (back (m:=f) (n:=2) w) z+c) := by
    dsimp only [g]
    rw [onPlane,endpoint_dualFrame]
    have dec : dot w (Fin.append v z)=dot (front (m:=f) (n:=2) w) v+dot (back (m:=f) (n:=2) w) z := by
      simp [dot,front,back,Fin.sum_univ_add]
    change σ*eval (back (Fin.append v z)) P+(dot w (Fin.append v z)+_)+c=_
    rw [dec,show back (Fin.append v z)=z from funext (Fin.append_right v z)]
    simp [dot];ring
  simp only [show ∀ v z,frame.symm.toEquiv (v,z)=Fin.append v z from fun _ _ ↦ rfl,value,AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,sum_char_dot ψ nt]
  rw [←Finset.mul_sum]
  simp only [←AddChar.map_add_eq_mul]
  rfl

/-- The two endpoint masks and the free orthogonality are imposed
before taking the absolute value of the binary cubic and ratio sums. -/
theorem binary_exactTrace (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k (f+2) × Vec k t)) (P : Poly k 2)
    (onPlane : ∀ a,eval (e.symm (a,0)) F=eval (back (m:=f) (n:=2) a) P)
    (h l : Vec k n) (outside : (e h).2≠0) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    piece F e ψ h l=(Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^f*
      ∑ U∈binaryScalars e F h l,∑ ρ∈quadricZeroCentreRatios k,binaryTrace e F h l P ψ U ρ := by
  let X (b r : k) := {x | appendMask {z | (e z).2≠0} h x ∧ (e (x+(r/(b+r)) • h)).2=0}
  let g (b r : k) (x : Vec k n) := b*eval x F+r*eval (x+h) F+dot l x
  let f₁ (b r : k) := phaseSum ψ (X b r) (g b r)
  have one (b r : k) : phaseSum ψ {x | appendMask {z | (e z).2≠0} h x ∧ b*r*(b+r)≠0 ∧ (e (x+(r/(b+r)) • h)).2=0}
      (g b r)=if b*r*(b+r)≠0 ∧ True then f₁ b r else 0 := by
    by_cases ok : b*r*(b+r)≠0
    · rw [ite_eq_left ⟨ok,trivial⟩]
      apply congrArg (fun A ↦ phaseSum ψ A (g b r))
      ext x
      exact ⟨fun q ↦ ⟨q.1,q.2.2⟩,fun q ↦ ⟨q.1,ok,q.2⟩⟩
    · rw [ite_eq_right (fun h ↦ ok h.1)]
      unfold phaseSum
      exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right (fun hx ↦ ok hx.2.1)
  change (Fintype.card k:ℂ)⁻¹^2*(∑ b : k,∑ r : k,phaseSum ψ _ (g b r))=_
  simp_rw [one]
  rw [quadricZeroCentre_scalarChangeOn (fun _ ↦ True) f₁,mul_assoc]
  apply congrArg (_ * ·)
  rw [binaryScalars,Finset.mul_sum]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U _
  by_cases nu : U=0
  · simp [nu]
  simp only [and_true]
  have slice (ρ : k) (hin : ρ∈quadricZeroCentreRatios k) :
      f₁ (U/ρ) (U/(1-ρ))=(if front (m:=f) (n:=2) (normalCovector e (l+U • gradientAt F h))=0 then (Fintype.card k:ℂ)^f else 0)*
        binaryTrace e F h l P ψ U ρ := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hin).2
    obtain ⟨_,_,ratio⟩ := quadricZeroCentre_scalar_inverse U ρ nu n0 n1
    dsimp only [f₁,X,g]
    rw [ratio,binary_slice F hom e P onPlane h l outside ψ nt U ρ nu n0 n1]
  rw [Finset.sum_congr rfl slice]
  by_cases compatible : front (m:=f) (n:=2) (normalCovector e (l+U • gradientAt F h))=0
  · simp only [compatible,ite_true,←Finset.mul_sum,and_true]
  · simp [compatible]

omit [NeZero (2:k)] [NeZero (3:k)] in
theorem binaryScalars_subsingleton (e : Vec k n ≃ₗ[k] (Vec k (f+2) × Vec k t)) (F : Poly k n) (h l : Vec k n)
    (active : front (m:=f) (n:=2) (normalCovector e (gradientAt F h))≠0) :
    (binaryScalars e F h l : Set k).Subsingleton := by
  let linear (v : Vec k n) := front (m:=f) (n:=2) (normalCovector e v)
  have eq (U : k) : linear (l+U • gradientAt F h)=linear l+U • linear (gradientAt F h) := by
    funext i
    change (l+U • gradientAt F h) ⬝ᵥ _=l ⬝ᵥ _+U*(gradientAt F h ⬝ᵥ _)
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  intro u hu v hv
  have one : linear (l+u • gradientAt F h)=0 := (Finset.mem_filter.mp hu).2.2
  have two : linear (l+v • gradientAt F h)=0 := (Finset.mem_filter.mp hv).2.2
  rw [eq] at one two
  exact smul_left_injective k active (add_left_cancel (one.trans two.symm))

/-- With nonzero binary cubic and active free output the original
zero-centre term saves one half-power over its full-dimensional size.
When no scalar matches the original frequency it vanishes exactly. -/
theorem binary_halfPower (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k (f+2) × Vec k t)) (P : Poly k 2) (cubic : P.IsHomogeneous 3) (nz : P≠0)
    (onPlane : ∀ a,eval (e.symm (a,0)) F=eval (back (m:=f) (n:=2) a) P)
    (h l : Vec k n) (outside : (e h).2≠0)
    (active : front (m:=f) (n:=2) (normalCovector e (gradientAt F h))≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (p3 : ringChar k≠3) (size : 3<Fintype.card k) :
    (binaryScalars e F h l=∅ → piece F e ψ h l=0) ∧
      ‖piece F e ψ h l‖≤2*residueSize k^f*Real.sqrt (residueSize k) := by
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have tr := binary_exactTrace F hom e P onPlane h l outside ψ nt
  have empty (none : binaryScalars e F h l=∅) : piece F e ψ h l=0 := by rw [tr,none,Finset.sum_empty,mul_zero]
  refine ⟨empty,?_⟩
  rcases (binaryScalars e F h l).eq_empty_or_nonempty with void | ⟨U,hu⟩
  · rw [empty void,norm_zero]
    positivity
  have only : binaryScalars e F h l={U} := Finset.ext fun b ↦ ⟨fun hb ↦ Finset.mem_singleton.mpr
    (binaryScalars_subsingleton e F h l active hb hu),fun eq ↦ (Finset.mem_singleton.mp eq) ▸ hu⟩
  obtain ⟨v,nv⟩ := binaryResidual_direction P cubic nz size
  have bound (ρ : k) (hr : ρ∈quadricZeroCentreRatios k) :
      ‖binaryTrace e F h l P ψ U ρ‖≤2*q*Real.sqrt q := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hr).2
    have scale : U/(ρ*(1-ρ))≠0 := div_ne_zero (Finset.mem_filter.mp hu).2.1 (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))
    exact binaryResidual_weil P cubic v nv _ scale _ _ ψ nt p3
  have sums : ‖∑ ρ∈quadricZeroCentreRatios k,binaryTrace e F h l P ψ U ρ‖≤q*(2*q*Real.sqrt q) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ρ∈quadricZeroCentreRatios k,2*q*Real.sqrt q := Finset.sum_le_sum bound
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [q,residueSize]; exact_mod_cast Finset.card_le_univ (quadricZeroCentreRatios k)) (by positivity)
  rw [tr,only,Finset.sum_singleton,norm_mul,norm_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  change q⁻¹^2*q^f*_≤2*q^f*Real.sqrt q
  exact (mul_le_mul_of_nonneg_left sums (by positivity)).trans_eq (by field_simp)

end DimensionGrowth.RationalPlaneZeroCentre
