/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeFactorLevel
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorCompatibility
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositePolar
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre

/-! The exceptional original scalar pair has a whole compatible
centre plane. The factor deletions there depend only on the shift. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

private theorem tangentGradient_eq_shift {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) (M : Mat k 6) (sym : M.IsSymm)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) (h : Vec k 9) :
    front (n:=3) (gradientAt F h)=quadricZeroCentreShift M B (front (n:=3) h) (back (m:=6) h) := by
  let R := splitEndpointCoordinates k 6 3
  have values (x : Vec k 9) : eval x F=quadricZeroCentreModel M B (fun s ↦ eval s c) (R x).1 (R x).2 :=
    (congrArg (fun t ↦ eval t F) (R.symm_apply_apply x)).symm.trans (model _ _)
  funext i
  let a : Vec k 6 := Pi.single i 1
  let A := Fin.append a (0 : Vec k 3)
  have coords : R A=(a,0) := R.apply_symm_apply (a,0)
  have grad := largeTernary_tangentGradient hom R.toLinearMap M sym B bh c ch values A
    (congrArg Prod.snd coords) h
  change A ⬝ᵥ gradientAt F h=(R A).1 ⬝ᵥ quadricZeroCentreShift M B (R h).1 (R h).2 at grad
  rw [coords] at grad
  change (∑ j : Fin (6+3),A j*gradientAt F h j)=a ⬝ᵥ quadricZeroCentreShift M B (front (n:=3) h) (back (m:=6) h) at grad
  rw [Fin.sum_univ_add] at grad
  simpa [A,a,dotProduct,front,Pi.single_apply,ite_mul,-Fin.natAdd_eq_addNat] using grad

private theorem factor_vanishes_only_on_normal {k : Type} [Field k] (l : Dual k (Vec k 3)) (nl : l≠0)
    (only : ∀ z : Vec k 2,l (flagTailLift z)=0) (t : Vec k 3) : l t=0 ↔ t 0=0 := by
  let e : Vec k 3 := ![1,0,0]
  have rep (x : Vec k 3) : x=x 0 • e+flagTailLift (Fin.tail x) := by
    funext i
    fin_cases i
    · simp [e,flagTailLift]
    · simp [e,flagTailLift,Fin.tail]
    · simp [e,flagTailLift]
      rfl
  have value (x : Vec k 3) : l x=x 0*l e := by
    have eq := congrArg l (rep x)
    simpa only [map_add,map_smul,only,smul_eq_mul,add_zero] using eq
  have ne : l e≠0 := fun zero ↦ nl (LinearMap.ext fun x ↦ by rw [value,zero,mul_zero];rfl)
  rw [value,mul_eq_zero,or_iff_left ne]

set_option maxHeartbeats 650000 in
theorem rankThree_factor_spike_pair : ∃ (K : ℝ) (p₀ : ℕ),0<K ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) →
    ∀ (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3),l≠0 →
    (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
    ∀ (h w : Vec k 9) (b r : k),spike L (front (n:=3) w) l (back (m:=6) h) b r →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    let O := {t : Vec k 3 | t 0≠0 ∧ l t≠0}
    ‖phaseSum ψ {x | appendMask {x | back (m:=6) x∈O} h x ∧
        quadricCentreCoefficient (back (m:=6) x) (back (m:=6) h) b r≠0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)‖≤K*residueSize k^(6:ℕ) := by
  obtain ⟨K,p₀,pos,plane⟩ := rankThree_factorPlaneSum
  refine ⟨K,max p₀ 2,pos,?_⟩
  intro k _ _ _ _ char F hom M sym rank B bh c ch model l L nl kill out h w b r good ψ nt O
  let σ := b+r
  let ρ := r/σ
  let U := σ*ρ*(1-ρ)
  let f := w+U • gradientAt F h
  let p : Vec k 3 := back (m:=6) h
  let v : Vec k 6 := front (n:=3) f
  let η : Vec k 3 := back (m:=6) f
  have den : σ≠0 := right_ne_zero_of_mul good.1
  have nρ : ρ≠0 := div_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul good.1)) den
  have residual : 1-ρ=b/σ := by
    dsimp only [ρ]
    calc
      1-r/σ = σ/σ-r/σ := by rw [div_self den]
      _ = (σ-r)/σ := (sub_div ..).symm
      _ = b/σ := by simp [σ]
  have nr : 1-ρ≠0 := by
    rw [residual]
    exact div_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul good.1)) den
  have scale : U=b*r/σ := by
    have product : σ*ρ=r := by rw [mul_comm,show ρ=r/σ from rfl,div_mul_cancel₀ _ den]
    rw [show U=σ*ρ*(1-ρ) from rfl,product,residual,←mul_div_assoc,mul_comm r b]
  have vzero : L v=0 := by
    change L (front (n:=3) w+U • front (n:=3) (gradientAt F h))=0
    rw [map_add,map_smul,tangentGradient_eq_shift hom M sym B bh c ch model h,quadricZeroCentreShift,
      map_add,map_smul,kill,smul_zero,zero_add,out,smul_smul,scale]
    exact good.2.2
  have kernel := commonFactor_image_eq_ker M (by omega) B l nl L kill out
  have tangent (t : Vec k 3) (valid : t 0≠0) :
      v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ l t=0 := by
    rw [kernel,LinearMap.mem_ker,map_add,map_smul,vzero,zero_add,out,smul_smul,smul_eq_zero,mul_eq_zero]
    have tn : t≠0 := fun z ↦ valid (congrFun z 0)
    simp [den,tn]
  have odd : ringChar k≠2 := by omega
  let ray (t : Vec k 3) := quadricCentredRay F ψ σ v η t
  have masks : {x | appendMask {x | back (m:=6) x∈O} h x ∧
        quadricCentreCoefficient (back (m:=6) x) p b r≠0}=
      {x | appendMask {x | back (m:=6) x∈O} h x ∧ (back (m:=6) (x+ρ • h)) 0≠0} := by
    ext x
    exact and_congr_right (fun _ ↦ not_congr (quadricCentre_coefficient_zero_iff (back (m:=6) x) p b r den))
  rw [masks,Pencil.normalCentre_fixedPair_dimension ψ hom (fun t ↦ t∈O) (fun t ↦ t 0≠0) h w b r den,
    norm_mul,AddChar.norm_apply,one_mul]
  let keep (t : Vec k 3) := t 0≠0 ∧ ((t-ρ • p)∈O ∧ (t+(1-ρ) • p)∈O)
  have ends : (∑ t : Vec k 3,if keep t then ray t else 0)=
      ∑ t : Vec k 3,if t 0≠0 ∧ (t 0+ -(ρ*p 0)≠0 ∧ t 0+(1-ρ)*p 0≠0) then ray t else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [keep]
    by_cases valid : t 0≠0
    swap
    · simp [valid]
    by_cases marked : l t=0
    · have left : l (t-ρ • p)≠0 := by simpa [map_sub,map_smul,marked] using mul_ne_zero nρ good.2.1
      have right : l (t+(1-ρ) • p)≠0 := by simpa [map_add,map_smul,marked] using mul_ne_zero nr good.2.1
      apply ite_congr _ (fun _ ↦ rfl) (fun _ ↦ rfl)
      apply propext
      have first : (t-ρ • p) 0≠0 ↔ t 0+ -(ρ*p 0)≠0 := by
        rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
      exact ⟨fun a ↦ ⟨a.1,first.mp a.2.1.1,a.2.2.1⟩,
        fun a ↦ ⟨a.1,⟨first.mpr a.2.1,left⟩,⟨a.2.2,right⟩⟩⟩
    · have van := quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt odd σ den v η t valid
        (fun live ↦ marked ((tangent t valid).mp live))
      simp [ray,van]
  have fit : ‖∑ t : Vec k 3,if keep t then ray t else 0‖≤K*residueSize k^(6:ℕ) := by
    rw [ends]
    by_cases off : ∃ z : Vec k 2,l (flagTailLift z)≠0
    · exact plane k ((le_max_left ..).trans_lt char) F M sym rank B bh c ch model l L off kill out
        σ den v vzero η (-(ρ*p 0)) ((1-ρ)*p 0) ψ nt
    have only : ∀ z : Vec k 2,l (flagTailLift z)=0 := fun z ↦ not_ne_iff.mp (fun n ↦ off ⟨z,n⟩)
    have zero : (∑ t : Vec k 3,if t 0≠0 ∧ (t 0+ -(ρ*p 0)≠0 ∧ t 0+(1-ρ)*p 0≠0) then ray t else 0)=0 := by
      apply Finset.sum_eq_zero
      intro t _
      split_ifs with hit
      · exact quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt odd σ den v η t hit.1
          (fun live ↦ hit.1 ((factor_vanishes_only_on_normal l nl only t).mp ((tangent t hit.1).mp live)))
      · rfl
    rw [zero,norm_zero]
    positivity
  refine (Eq.le ?_).trans fit
  apply congrArg norm
  apply Finset.sum_congr rfl
  intro t _
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

end DimensionGrowth.QuadricRegularFactor
