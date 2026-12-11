/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareNormalLayers
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquarePlaneTrace
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquarePlaneConstancy
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareNormalOutput

/-! The two compatible planes of a multi-output square radical polar give
the sharp bound outside a single five-dimensional frequency subspace. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineSquarePlane

theorem levelBounds {k : Type} [Field k] [Fintype k] [NeZero (2:k)] (high : 4<ringChar k)
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=5)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (multi : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (a : M.mulVecLin.ker) (na : a≠0) (γ : k) (ng : γ≠0)
    (radical : ∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B t=γ*(t 0)^2)
    (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t) :
    ∃ W : Submodule k (Vec k 9),finrank k W≤5 ∧ ∀ (σ : k),σ≠0 → ∀ (v : Vec k 6) (l : Vec k 3)
      (u d : k) (ψ : AddChar k ℂ),ψ≠1 →
      let X := ∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then quadricCentredRay F ψ σ v l t else 0
      ‖X‖≤2*residueSize k^(11/2:ℝ) ∧ (Fin.append v l∉W → ‖X‖≤6*residueSize k^(5:ℝ)) := by
  let Q := quadricZeroCentreRestriction B
  have qh (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (bh i)
  obtain ⟨J,right⟩ := generalizedInverse M
  obtain ⟨f,L,af,al,aq,out,inside⟩ := dehomogenized M sym rank B bh a na γ radical
  let δ (z : Vec k 2) := L z+binaryValues Q z
  have zero : δ 0=0 := by
    have b0 : binaryValues Q 0=0 := funext fun i ↦ by
      change eval (0 : Vec k 2) (Q i)=0
      have hv := (qh i).eval_smul (0:k) (0 : Vec k 2)
      simpa only [zero_smul,zero_pow (by decide : 2≠0),zero_mul] using hv
    simp [δ,b0]
  obtain ⟨W,dim,flatSpace⟩ := flatFrequencySpace M L Q qh multi a.val (fun h ↦ na (Subtype.ext h))
    a.property al aq f (obstruction M J c δ)
  refine ⟨W,dim,?_⟩
  intro σ ns v l u d ψ nt X
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let μ := -(a.val ⬝ᵥ v)/(σ*γ)
  have compat (t : Vec k 3) : v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ (t 0)^2=μ := by
    rw [quadricRankFive_image_iff_radical M sym rank a na,dotProduct_add,dotProduct_smul,radical,smul_eq_mul]
    change _ ↔ _ = -(a.val ⬝ᵥ v)/(σ*γ)
    rw [eq_div_iff (mul_ne_zero ns ng)]
    constructor <;> intro h <;> linear_combination h
  let T := quadricCentredRay F ψ σ v l
  have dead (t : Vec k 3) (ny : t 0≠0) (no : (t 0)^2≠μ) : T t=0 :=
    quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt (by omega) σ ns v l t ny (fun h ↦ no ((compat t).mp h))
  have each (y : k) (ny : y≠0) (root : y^2=μ) :
      ‖∑ z : Vec k 2,T (Fin.cons y z)‖≤q^(11/2:ℝ) ∧
      (Fin.append v l∉W → ‖∑ z : Vec k 2,T (Fin.cons y z)‖≤3*q^(5:ℝ)) := by
    have hits (z) := (compat (normal y z)).mpr (by simpa [normal] using root)
    obtain ⟨coarse,fine⟩ := planeTrace high F M sym rank J right B bh c ch model σ y ns ny v l hits ψ nt
    refine ⟨coarse,fun outside ↦ fine (fun constant ↦ outside ?_)⟩
    let r := σ*y^2
    let b := J (v+r • f)
    have center : v+r • f∈M.mulVecLin.range := by
      apply (quadricRankFive_image_iff_radical M sym rank a na _).mpr
      have eq := (eq_div_iff (mul_ne_zero ns ng)).mp root
      rw [dotProduct_add,dotProduct_smul,af,smul_eq_mul]
      change _+(σ*y^2)*γ=0
      linear_combination eq
    have eq := flatEquation M sym J right B bh c ch f δ zero out inside σ y ns ny v l constant
    have mem := flatSpace r (mul_ne_zero ns (pow_ne_zero _ ny)) b l eq
    rwa [show M *ᵥ b=v+r • f from right _ center,add_sub_cancel_right] at mem
  refine ⟨layers (by omega) T μ u d _ (Real.rpow_nonneg qp.le _) dead (fun y h r ↦ (each y h r).1),?_⟩
  intro off
  simpa only [mul_assoc,show (2:ℝ)*3=6 by norm_num,←mul_assoc] using
    layers (by omega) T μ u d _ (mul_nonneg (by norm_num) (Real.rpow_nonneg qp.le _)) dead
      (fun y h r ↦ (each y h r).2 off)

end DimensionGrowth.NineSquarePlane
