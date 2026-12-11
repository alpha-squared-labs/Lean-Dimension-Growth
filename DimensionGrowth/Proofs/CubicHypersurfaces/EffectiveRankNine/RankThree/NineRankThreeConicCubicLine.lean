/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalCentre
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNormalCubicLine
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase

/-! Along a marked normal line the cubic leading coefficient survives
tangential completion of the square whenever the quadratic outputs
vanish on its direction. The tangential frequency is affine in the
line parameter, so partial compatibility costs all but one value. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricConic_cubicLine_bound {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {N : ℕ}
    (large : 3<ringChar k) (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t)
    (σ : k) (ns : σ≠0) (v : Vec k N) (l t u : Vec k 3) (nt₀ : t 0≠0) (yu : u 0=0)
    (zero : ∀ i,eval u (B i)=0) (leading : eval u c≠0) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ‖∑ s : k,quadricCentredRay F ψ σ v l (t+s • u)‖≤2*residueSize k^((N:ℝ)-M.rank/2+1/2) := by
  let q := residueSize k
  let H := v+σ • quadricZeroCentreOutputs B t
  let W : Vec k N := fun i ↦ σ*((quadricHessian k 3 (B i))*ᵥu) ⬝ᵥ t
  have affine (s : k) : v+σ • quadricZeroCentreOutputs B (t+s • u)=H+s • W := by
    ext i
    simp only [H,W,Pi.add_apply,Pi.smul_apply,smul_eq_mul,quadricZeroCentreOutputs,
      quadric_normalIncrement (bh i),mulVec_smul,smul_dotProduct,(bh i).eval_smul,zero,mul_zero,add_zero]
    ring
  let f (s : k) := quadricCentredRay F ψ σ v l (t+s • u)
  let Z := univ.filter fun s : k ↦ H+s • W∈M.mulVecLin.range
  let scale₀ := σ*t 0
  have nScale : scale₀≠0 := mul_ne_zero ns nt₀
  have y (s : k) : (t+s • u) 0=t 0 := by simp [yu]
  have coeff (s : k) : quadricCentreCoefficient (t+s • u) 0 σ 0=scale₀ := by simp [quadricCentreCoefficient,scale₀,y]
  have freq (s : k) : quadricCentreFrequency M B 0 v (t+s • u) 0 σ 0=H+s • W := by simp [quadricCentreFrequency,affine]
  let phase (s : k) := quadricCentrePhase M B (fun z ↦ eval z c) 0 v (t+s • u) 0 l σ 0
  have read (s : k) : (∑ x : Vec k N,ψ (phase s x))=f s := by simp only [phase,f,quadricCentredRay,quadricCentrePhase,zero_mul,add_zero,model]
  have norm (s : k) (keep : s∈Z) : ‖f s‖=q^((N:ℝ)-M.rank/2) := by
    rw [←read]
    exact (quadricRegularCentre_tangentSum ψ nt (by omega) M sym B _ 0 v _ 0 l σ 0 ((coeff s).trans_ne nScale)).2 (by rw [freq];exact (mem_filter.mp keep).2)
  have gone (s : k) (miss : s∉Z) : f s=0 := by
    apply quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt (by omega) σ ns v l _ ((y s).trans_ne nt₀)
    exact fun h ↦ miss (mem_filter.mpr ⟨mem_univ _,affine s ▸ h⟩)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have qo : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  change ‖∑ s : k,f s‖≤2*q^_
  by_cases small : Z.card≤1
  · rw [←sum_subset (subset_univ Z) (fun s _ miss ↦ gone s miss)]
    have sum := (norm_sum_le (s:=Z) (f:=f)).trans (sum_le_sum (fun s keep ↦ (norm s keep).le))
    rw [sum_const,nsmul_eq_mul] at sum
    calc
      _ ≤ _ := sum
      _ ≤ 2*q^((N:ℝ)-M.rank/2) := mul_le_mul_of_nonneg_right (by exact_mod_cast small.trans (by decide : 1≤2)) (Real.rpow_nonneg qp.le _)
      _ ≤ 2*q^((N:ℝ)-M.rank/2+1/2) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qo (by linarith)) (by norm_num)
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (by omega : 1<Z.card)
  let R := M.mulVecLin.range
  have wa : H+a • W∈R := (mem_filter.mp ha).2
  have wb : H+b • W∈R := (mem_filter.mp hb).2
  have inW : W∈R := by
    have d := R.sub_mem wb wa
    rw [show H+b • W-(H+a • W)=(b-a) • W by rw [sub_smul];abel] at d
    simpa [smul_smul,sub_ne_zero.mpr ne.symm] using R.smul_mem (b-a)⁻¹ d
  have inH : H∈R := by simpa only [add_sub_cancel_right] using R.sub_mem wa (R.smul_mem a inW)
  obtain ⟨w,hw⟩ := inW
  obtain ⟨h,hh⟩ := inH
  let G := (quadraticChar k scale₀:ℂ)^M.rank*∑ x : Vec k N,ψ (quad M x)
  let A := σ*eval u c
  let D := σ*eval u (polar c t)-quad M w/(4*scale₀)
  let E := σ*eval t (polar c u)+dot l u-(w ⬝ᵥ (M*ᵥh)+h ⬝ᵥ (M*ᵥw))/(4*scale₀)
  let J := σ*eval t c+dot l t-quad M h/(4*scale₀)
  have value (s : k) : f s=ψ (cubicValue A D E J s)*G := by
    have comp : M*ᵥ(h+s • w)=quadricCentreFrequency M B 0 v (t+s • u) 0 σ 0 := by
      rw [freq,mulVec_add,mulVec_smul,show M*ᵥh=H from hh,show M*ᵥw=W from hw]
    have stat := quadricRegularCentre_stationaryPhase ψ nt (by omega) M sym B (fun z ↦ eval z c) 0 v _ 0 l σ 0 ((coeff s).trans_ne nScale) (h+s • w) comp
    dsimp only at stat
    rw [coeff] at stat
    rw [←read,show (∑ x : Vec k N,ψ (phase s x))=_ from stat]
    apply congrArg (fun z : k ↦ ψ z*G)
    have scale : polar c (s • u)=s • polar c u := (Fintype.linearCombination k (fun i ↦ pderiv i c)).map_smul s u
    simp only [quadricCentrePhase,quadricZeroCentreModel,quad,zero_dotProduct,zero_mul,dotProduct_zero,add_zero,
      cubicResidue_addPolars ch,ch.eval_smul,scale,smul_eq_C_mul,map_mul,eval_C,(cubicPolar_homogeneous ch t).eval_smul,
      A,D,E,J,cubicValue,show ∀ p q : Vec k 3,dot p q=p ⬝ᵥ q from fun _ _ ↦ rfl,
      show ∀ p q : Vec k N,dot p q=p ⬝ᵥ q from fun _ _ ↦ rfl,
      mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  have gauss := norm a ha
  rw [value,norm_mul,AddChar.norm_apply,one_mul] at gauss
  simp_rw [value]
  rw [←sum_mul,norm_mul,gauss]
  have character := cubicCharacterSum_bound ψ nt (by omega) A D E J (mul_ne_zero ns leading)
  exact (mul_le_mul_of_nonneg_right character (Real.rpow_nonneg qp.le _)).trans_eq (by
    rw [Real.rpow_add qp,←Real.sqrt_eq_rpow];ring)

end DimensionGrowth
