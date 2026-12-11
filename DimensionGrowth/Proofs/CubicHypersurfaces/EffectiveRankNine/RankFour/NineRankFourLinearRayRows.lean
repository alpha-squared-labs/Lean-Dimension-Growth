/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourLinearRayCone
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourDualLine
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! A nonzero value of the original linear ray coefficient leaves at most
one exceptional scalar ratio. The two original endpoint masks are retained. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil
variable {k : Type} [Field k]

/-- Twice the linear ray coefficient at a fixed normalized direction. -/
def rayLinear (q : Vec k 3) (m : Vec k 6) (w : Vec k 9) :=
  2*q 0*dot (back (m:=6) w) q-dot m (front (n:=3) w)

theorem rayLinear_lift (M : Mat k 6) (sym : M.IsSymm) (B : Fin 6 → Poly k 3) (q : Vec k 3) (m : Vec k 6)
    (mm : M*ᵥm=quadricZeroCentreOutputs B q) (w : Vec k 9) (y : Vec k 6) (vy : M*ᵥy=front (n:=3) w) :
    eval q (rayCut B y (back (m:=6) w))=rayLinear q m w := by
  rw [rayCut_eval,rayLinear,←vy,show dot m (M*ᵥy)=dot y (quadricZeroCentreOutputs B q) from (sym.dotProduct_mulVec_comm (x:=m) (y:=y)).trans (congrArg (dot y) mm)]

theorem rayLinear_add_smul (q : Vec k 3) (m : Vec k 6) (w g : Vec k 9) (s : k) :
    rayLinear q m (w+s • g)=rayLinear q m w+s*rayLinear q m g := by
  change 2*q 0*((back (m:=6) (n:=3) w+s • back (m:=6) (n:=3) g) ⬝ᵥ q)-m ⬝ᵥ (front (m:=6) (n:=3) w+s • front (m:=6) (n:=3) g)=_
  rw [add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul];unfold rayLinear dot;simp only [smul_eq_mul,dotProduct];ring

private theorem linearScalarCount [Fintype k] (a b : k) (na : a≠0) :
    (univ.filter fun s : Vec k 2 ↦ s 0*s 1*(s 0+s 1)≠0 ∧ a+s 0*s 1/(s 0+s 1)*b=0).card≤Fintype.card k := by
  rw [←card_univ];apply card_le_card_of_injOn (fun s ↦ s 0) (fun _ _ ↦ mem_univ _)
  intro s hs t ht eq0
  obtain ⟨hs',zs⟩ := (mem_filter.mp hs).2
  obtain ⟨ht',zt⟩ := (mem_filter.mp ht).2
  have nb : b≠0 := fun z ↦ na (by simpa only [z,mul_zero,add_zero] using zs)
  have rat := mul_right_cancel₀ nb (add_left_cancel (zs.trans zt.symm))
  have den := right_ne_zero_of_mul hs'
  have den' := right_ne_zero_of_mul ht'
  have ns := left_ne_zero_of_mul (left_ne_zero_of_mul hs')
  change s 0=t 0 at eq0;rw [←eq0] at den' rat
  field_simp [den,den'] at rat
  have eq1 : s 1=t 1 := by apply mul_left_cancel₀ ns;linear_combination rat
  funext i;fin_cases i;exact eq0;exact eq1

theorem activeRay_average :
    ∃ (A : ℝ) (p₀ : ℕ), 0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (C : Poly k 3),C.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t) →
    ∀ (J : Dual k (Vec k 3)),J≠0 → (∀ P∈(quadricRadicalOutputMap M B).range,functionalPolynomial J∣P) →
    ∀ (q : Vec k 3) (m : Vec k 6),J q=0 → M*ᵥm=quadricZeroCentreOutputs B q →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (h w : Vec k 9),free M B (front (n:=3) w) (back (m:=6) h) → rayLinear q m w≠0 →
      ‖scalarPlaneAverage (quadricPhysicalPair F ψ h w)‖≤ A*residueSize k^(11/2:ℝ) := by
  obtain ⟨A,p,pos,cone⟩ := linearRayCone
  refine ⟨A+4,max p 2,by linarith,?_⟩
  intro k _ _ _ _ char F hom M sym rk B bh ess C ch model J nj div q m jq mm ψ nt h w fr sig
  obtain ⟨y,g,vy,gg⟩ := freeLifts hom M sym B bh C ch model h w fr
  let Q := residueSize k
  let U (s : Vec k 2) := s 0*s 1/(s 0+s 1)
  let bad := univ.filter fun s : Vec k 2 ↦ s 0*s 1*(s 0+s 1)≠0 ∧ rayLinear q m w + U s * rayLinear q m (gradientAt F h)=0
  let T := quadricPhysicalPair F ψ h w
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have high : (bad.card:ℝ)≤2*Q := by
    change _≤2*(Fintype.card k:ℝ)
    exact_mod_cast (linearScalarCount _ _ sig).trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))
  have each (s : Vec k 2) : ‖T s‖≤A*Q^(11/2:ℝ)+(if s∈bad then 2*Q^6 else 0) := by
    by_cases isBad : s∈bad
    · rw [ite_eq_left isBad]
      exact (coarse_pair F M sym rk B bh ess _ model ψ nt (by omega) h w s).trans
        (le_add_of_nonneg_left (mul_nonneg pos.le (Real.rpow_nonneg qp.le _)))
    rw [ite_eq_right isBad,add_zero]
    by_cases live : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [show T s=0 from ite_eq_right live,norm_zero]
      exact mul_nonneg pos.le (Real.rpow_nonneg qp.le _)
    let σ := s 0+s 1
    let ρ := s 1/σ
    let f := w+U s • gradientAt F h
    have den : σ≠0 := right_ne_zero_of_mul live
    have scalar : σ*ρ*(1-ρ)=U s := by
      dsimp only [ρ,U,σ] at *
      field_simp [den]
      ring
    have lift : M*ᵥ(y+U s • g)=front (n:=3) f := by rw [mulVec_add,mulVec_smul,vy,gg];rfl
    have nonzero : eval q (rayCut B (y+U s • g) (back (m:=6) f))≠0 := by
      intro z;apply isBad;apply mem_filter.mpr;refine ⟨mem_univ _,live,?_⟩
      rw [←rayLinear_add_smul,←rayLinear_lift M sym B q m mm f (y+U s • g) lift];exact z
    have bound := cone k ((le_max_left ..).trans_lt char) F M sym rk B bh ess C ch model J nj div q jq _
      (y+U s • g) lift (back (m:=6) f) nonzero σ (-(ρ*back (m:=6) (n:=3) h 0))
      ((1-ρ)*back (m:=6) (n:=3) h 0) den ψ nt
    change ‖quadricPhysicalPair F ψ h w s‖≤_
    rw [quadricPhysicalPair_centre hom ψ h w s live,norm_mul,AddChar.norm_apply,one_mul]
    change ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+ -(ρ*back (m:=6) (n:=3) h 0)≠0 ∧
      t 0+(1-ρ)*back (m:=6) (n:=3) h 0≠0) then quadricCentredRay F ψ σ
      (front (n:=3) (w+(σ*ρ*(1-ρ)) • gradientAt F h))
      (back (m:=6) (w+(σ*ρ*(1-ρ)) • gradientAt F h)) t else 0‖≤_
    rw [scalar]
    exact bound
  apply average_norm_le
  apply (sum_le_sum (fun s _ ↦ each s)).trans
  rw [sum_add_distrib,sum_const,card_univ,←sum_filter,sum_const,filter_mem_eq_inter,univ_inter,nsmul_eq_mul,nsmul_eq_mul]
  have all : (Fintype.card (Vec k 2):ℝ)=Q^2 := by simp [Vec,Q,residueSize]
  rw [all]
  have exceptional : (bad.card:ℝ)*(2*Q^6)≤4*Q^7 :=
    (mul_le_mul_of_nonneg_right high (by positivity)).trans_eq (by ring)
  have grow : Q^7≤Q^2*Q^(11/2:ℝ) := by
    rw [←Real.rpow_natCast Q 7,←Real.rpow_natCast Q 2,←Real.rpow_add qp]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  change Q^2*(A*Q^(11/2:ℝ))+(bad.card:ℝ)*(2*Q^6)≤Q^2*((A+4)*Q^(11/2:ℝ))
  linarith only [exceptional,mul_le_mul_of_nonneg_left grow (show (0:ℝ)≤4 by norm_num)]

end DimensionGrowth.NineRankFour
