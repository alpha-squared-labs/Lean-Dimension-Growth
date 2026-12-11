/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! A rational codimension-two centre plane may descend even when the
two distinguished geometric free planes are conjugate. When the cubic
vanishes on this larger plane, its full zero-centre contribution is a
linear character sum on the plane followed by a linear ratio sum. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
namespace RationalPlaneZeroCentre
variable {k : Type} [Field k] [Fintype k] {n m t : ℕ}

def piece (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t)) (ψ : AddChar k ℂ) (h l : Vec k n) : ℂ :=
  scalarPiece ψ F {x | (e x).2≠0} (fun _ x b r ↦ b*r*(b+r)≠0 ∧
    (e (x+(r/(b+r)) • h)).2=0) h l

def scalarSet (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t)) (h l : Vec k n) : Finset k :=
  Finset.univ.filter fun U : k ↦ U≠0 ∧ normalCovector e (l+U • gradientAt F h)=0

private theorem linear_fibre (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t))
    (l : Vec k n) (s : k) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    phaseSum ψ {x | (e x).2=0} (fun x ↦ dot l x+s)=
      (if normalCovector e l=0 then (Fintype.card k:ℂ)^m else 0)*ψ s := by
  unfold phaseSum
  rw [←e.symm.toEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [LinearEquiv.coe_toEquiv,e.apply_symm_apply,Set.mem_ofPred_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [endpoint_dualFrame]
  change (∑ a : Vec k m,ψ (normalCovector e l ⬝ᵥ a+tangentCovector e l ⬝ᵥ 0+s))=_
  simp only [dotProduct_zero,add_zero,AddChar.map_add_eq_mul]
  rw [←Finset.sum_mul]
  exact congrArg (·*ψ s) (sum_char_dot ψ nt (normalCovector e l))

private theorem centre_slice [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t)) (zero : ∀ x,(e x).2=0 → eval x F=0)
    (h l : Vec k n) (outside : (e h).2≠0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (U ρ : k) (nu : U≠0) (n0 : ρ≠0) (n1 : ρ≠1) :
    let b := U/ρ
    let r := U/(1-ρ)
    phaseSum ψ {x | appendMask {z | (e z).2≠0} h x ∧ (e (x+ρ • h)).2=0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot l x)=
      (if normalCovector e (l+U • gradientAt F h)=0 then (Fintype.card k:ℂ)^m else 0)*
        ψ (U*eval h F-ρ*(dot l h+2*U*eval h F)) := by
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
  rw [←linear_fibre e (l+U • gradientAt F h) (U*eval h F-ρ*(dot l h+2*U*eval h F)) ψ nt]
  unfold phaseSum
  conv_lhs => rw [←Equiv.sum_comp (Equiv.subRight (ρ • h))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.subRight_apply,Set.mem_ofPred_eq,test]
  split_ifs with hit
  · rw [shifted,hb,hr,cubicRegularPair_centre hom x h l σ ρ,wu,zero x hit,mul_zero,zero_add]
    congr 1
    ring
  · rfl

/-- An exact sum over the original pair, including the mask at both
endpoints. Every surviving scalar tests the gradient along the rational
centre plane. The remaining ratio is a linear character on k minus 0,1. -/
theorem exactTrace [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t)) (zero : ∀ x,(e x).2=0 → eval x F=0)
    (h l : Vec k n) (outside : (e h).2≠0) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    piece F e ψ h l=(Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^m*
      ∑ U∈scalarSet F e h l,ψ (U*eval h F)*
        ∑ ρ∈quadricZeroCentreRatios k,ψ (ρ*(-(dot l h+2*U*eval h F))) := by
  let X (b r : k) := {x | appendMask {z | (e z).2≠0} h x ∧ (e (x+(r/(b+r)) • h)).2=0}
  let g (b r : k) (x : Vec k n) := b*eval x F+r*eval (x+h) F+dot l x
  let f (b r : k) := phaseSum ψ (X b r) (g b r)
  have one (b r : k) : phaseSum ψ {x | appendMask {z | (e z).2≠0} h x ∧ b*r*(b+r)≠0 ∧ (e (x+(r/(b+r)) • h)).2=0}
      (g b r)=if b*r*(b+r)≠0 ∧ True then f b r else 0 := by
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
  rw [quadricZeroCentre_scalarChangeOn (fun _ ↦ True) f,mul_assoc]
  apply congrArg (_ * ·)
  rw [scalarSet,Finset.mul_sum]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro U _
  by_cases nu : U=0
  · simp [nu]
  simp only [and_true]
  have slice (ρ : k) (hin : ρ∈quadricZeroCentreRatios k) :
      f (U/ρ) (U/(1-ρ))=(if normalCovector e (l+U • gradientAt F h)=0 then (Fintype.card k:ℂ)^m else 0)*
        (ψ (U*eval h F)*ψ (ρ*(-(dot l h+2*U*eval h F)))) := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hin).2
    obtain ⟨_,_,ratio⟩ := quadricZeroCentre_scalar_inverse U ρ nu n0 n1
    dsimp only [f,X,g]
    rw [ratio,centre_slice F hom e zero h l outside ψ nt U ρ nu n0 n1]
    rw [←AddChar.map_add_eq_mul];congr 2;ring
  rw [Finset.sum_congr rfl slice]
  by_cases support : normalCovector e (l+U • gradientAt F h)=0
  · simp only [support,ite_true,←Finset.mul_sum,and_true]
  · simp [support]

omit [Fintype k] in
private theorem normal_add_smul (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t)) (l g : Vec k n) (U : k) :
    normalCovector e (l+U • g)=normalCovector e l+U • normalCovector e g := by
  funext i
  change (l+U • g) ⬝ᵥ _=l ⬝ᵥ _+U*(g ⬝ᵥ _)
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul]

theorem scalarSet_subsingleton (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t)) (h l : Vec k n)
    (transverse : normalCovector e (gradientAt F h)≠0) : (scalarSet F e h l : Set k).Subsingleton := by
  intro U hU V hV
  have one := (Finset.mem_filter.mp hU).2.2
  have two := (Finset.mem_filter.mp hV).2.2
  rw [normal_add_smul] at one two
  exact smul_left_injective k transverse (add_left_cancel (one.trans two.symm))

private theorem ratio_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (v : k) :
    ‖∑ r∈quadricZeroCentreRatios k,ψ (r*v)‖≤residueSize k ∧
      (v≠0 → ‖∑ r∈quadricZeroCentreRatios k,ψ (r*v)‖≤2) := by
  constructor
  · apply (norm_sum_le ..).trans
    simpa [AddChar.norm_apply,residueSize] using (show ((quadricZeroCentreRatios k).card:ℝ)≤Fintype.card k by
      exact_mod_cast Finset.card_le_univ (quadricZeroCentreRatios k))
  intro nz
  let R := quadricZeroCentreRatios k
  have eq : (∑ r∈R,ψ (r*v)) + ∑ r∈({0,1} : Finset k),ψ (r*v) = ∑ r : k,ψ (r*v) := by
    convert Finset.sum_sdiff (s₁:=({0,1} : Finset k)) (s₂:=Finset.univ) (Finset.subset_univ _) (f:=fun r ↦ ψ (r*v)) using 1
    simp [R,quadricZeroCentreRatios,Finset.sdiff_eq_filter,not_or]
  have complete : ∑ r : k,ψ (r*v)=0 := by
    simpa only [nz,ite_false,Nat.cast_zero] using AddChar.sum_mulShift v (AddChar.IsPrimitive.of_ne_one nt)
  have neg := eq_neg_of_add_eq_zero_left (eq.trans complete)
  change ‖∑ r∈R,ψ (r*v)‖≤2
  rw [neg,norm_neg]
  exact (norm_sum_le ..).trans (by simp [AddChar.norm_apply])

/-- For a cubic vanishing on the descended plane, the largest original
term can occur only when the plane gradient test and a further ratio
frequency equation both hold. Off the latter equation a full power is
saved. Empty scalar support gives exact vanishing. -/
theorem original_bounds [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (e : Vec k n ≃ₗ[k] (Vec k m × Vec k t)) (zero : ∀ x,(e x).2=0 → eval x F=0)
    (h l : Vec k n) (outside : (e h).2≠0) (transverse : normalCovector e (gradientAt F h)≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (two : 2≤m) :
    (scalarSet F e h l=∅ → piece F e ψ h l=0) ∧ ‖piece F e ψ h l‖≤residueSize k^(m-1) ∧
      ((∀ U∈scalarSet F e h l,dot l h+2*U*eval h F≠0) → ‖piece F e ψ h l‖≤2*residueSize k^(m-2)) := by
  let S := scalarSet F e h l
  let q := residueSize k
  have qpos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have val := exactTrace F hom e zero h l outside ψ nt
  refine ⟨fun empty ↦ by rw [val,empty,Finset.sum_empty,mul_zero],?_⟩
  rcases S.eq_empty_or_nonempty with em | ⟨U,hU⟩
  · change scalarSet F e h l=∅ at em
    rw [show piece F e ψ h l=0 by rw [val,em,Finset.sum_empty,mul_zero],norm_zero]
    exact ⟨pow_nonneg qpos.le _,fun _ ↦ mul_nonneg (by norm_num) (pow_nonneg qpos.le _)⟩
  have only : S={U} := Finset.ext fun u ↦ ⟨fun hu ↦ Finset.mem_singleton.mpr
    (scalarSet_subsingleton F e h l transverse hu hU),fun eq ↦ (Finset.mem_singleton.mp eq) ▸ hU⟩
  change scalarSet F e h l={U} at only
  rw [val,only,Finset.sum_singleton,norm_mul,norm_mul,norm_mul,AddChar.norm_apply,one_mul,norm_pow,norm_inv,norm_pow,Complex.norm_natCast]
  let v := -(dot l h+2*U*eval h F)
  have bd := ratio_bound ψ nt v
  change q⁻¹^2*q^m*‖∑ r∈quadricZeroCentreRatios k,ψ (r*v)‖≤q^(m-1) ∧ _
  have scale : q⁻¹^2*q^m=q^(m-2) := by
    calc
      q⁻¹^2*q^m=q⁻¹^2*(q^2*q^(m-2)) := by rw [←pow_add,show 2+(m-2)=m by omega]
      _ = q^(m-2) := by field_simp
  rw [scale]
  refine ⟨(mul_le_mul_of_nonneg_left bd.1 (pow_nonneg qpos.le _)).trans_eq ?_,?_⟩
  · rw [←pow_succ,show m-2+1=m-1 by omega]
  · intro off
    have nz := neg_ne_zero.mpr (off U (Finset.mem_singleton.mpr rfl))
    change q⁻¹^2*q^m*‖∑ r∈quadricZeroCentreRatios k,ψ (r*v)‖≤2*q^(m-2)
    rw [scale]
    exact (mul_le_mul_of_nonneg_left (bd.2 nz) (pow_nonneg qpos.le _)).trans_eq (mul_comm ..)

end RationalPlaneZeroCentre
end DimensionGrowth
