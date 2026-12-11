/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourIsotropicCone
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourQuadraticScalars
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourMiddleRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! Original averaged rows when the dual tangent quadric does not
contain the line traced by the translated frequency. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil

def varyingLift {k : Type} [Field k] (F : Poly k 9) (M : Mat k 6) (h w : Vec k 9) : Prop :=
  ∃ y g : Vec k 6, M*ᵥy=front (n:=3) w ∧ M*ᵥg=front (n:=3) (gradientAt F h) ∧
    ∃ U : k,quad M (y+U • g)≠0

theorem varying_average :
    ∃ (A : ℝ) (p₀ : ℕ), 0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (C : Poly k 3),C.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (h w : Vec k 9),varyingLift F M h w →
      ‖scalarPlaneAverage (quadricPhysicalPair F ψ h w)‖≤ A*residueSize k^(11/2:ℝ) := by
  obtain ⟨A,p,pos,cone⟩ := nonisotropic_centre
  refine ⟨A+4,max p 2,by linarith,?_⟩
  intro k _ _ _ _ char F hom M sym rk B bh ess C ch model ψ nt h w lifts
  obtain ⟨y,g,vy,gg,vary⟩ := lifts
  let Q := residueSize k
  let U (s : Vec k 2) := s 0*s 1/(s 0+s 1)
  let bad := univ.filter fun s : Vec k 2 ↦ s 0*s 1*(s 0+s 1)≠0 ∧ quad M (y+U s • g)=0
  let T := quadricPhysicalPair F ψ h w
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have high : (bad.card:ℝ)≤2*Q := by
    change _≤2*(Fintype.card k:ℝ)
    exact_mod_cast quadraticScalarCount M sym y g vary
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
    have nonzero : quad M (y+U s • g)≠0 := fun z ↦ isBad (mem_filter.mpr ⟨mem_univ _,live,z⟩)
    have bound := cone k ((le_max_left ..).trans_lt char) F M sym rk B bh ess C ch model _
      (y+U s • g) lift nonzero (back (m:=6) f) σ (-(ρ*back (m:=6) (n:=3) h 0))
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

theorem varying_free_rows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (C : Poly k 3),C.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
      if free M B (front (n:=3) (back z)) (back (m:=6) (front z)) ∧ varyingLift F M (front z) (back z)
      then scalarPlaneAverage (quadricPhysicalPair F ψ (front z) (back z)) else 0) A b := by
  obtain ⟨K,p,kp,amp⟩ := varying_average
  obtain ⟨A,b,p',nn,rows⟩ := free_middle_rows projection K kp
  refine ⟨A,b,max p p',nn,?_⟩
  intro k _ _ _ _ char F hom M sym rank B bh ess C ch model ψ nt
  let P (z : Vec k (9+9)) := free M B (front (n:=3) (back z)) (back (m:=6) (front z)) ∧ varyingLift F M (front z) (back z)
  have fit := rows k ((le_max_right ..).trans_lt char) F hom M sym rank B bh ess _ model ψ nt P (fun _ h ↦ h.1) (by
    intro z hz
    simpa only [quadricPhysical_regularAverage] using
      amp k ((le_max_left ..).trans_lt char) F hom M sym rank B bh ess C ch model ψ nt _ _ hz.2)
  simpa only [P,quadricPhysical_regularAverage] using fit

end DimensionGrowth.NineRankFour
