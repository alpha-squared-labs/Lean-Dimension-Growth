/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneConicPhase
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroConicGauss

/-! Summation over the actual directions and the actual ratios at a
nonzero rank-one binary output. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

/-- Frequencies with a nonzero main term contribute qψ(C) on each
direction; the other directions all satisfy the punctured-conic bound. -/
theorem quadricConic_direction_sum {ι : Type*} (D : Finset ι) (m A : ι → k) (μ B C : k)
    (hμ : μ≠0) (hm : ∀ g ∈ D, m g≠0) (ψ : AddChar k ℂ) (hψ : ψ≠1) (hchar : ringChar k≠2)
    (hK : ∀ z : k, z≠0 → ‖kloostermanSum ψ 1 z‖ ≤ 2*Real.sqrt (residueSize k)) :
    ‖(∑ ρ ∈ quadricZeroCentreRatios k, ∑ g ∈ D, quadricConicFibreSum ψ (m g) μ (A g) B C ρ) -
      ((D.filter (fun g ↦ A g=0 ∧ B=0)).card : ℂ) * ((Fintype.card k:ℂ)*ψ C)‖ ≤
      D.card*(2*Real.sqrt (residueSize k)+2) := by
  let T := (Fintype.card k:ℂ)*ψ C
  let top (g : ι) := if A g=0 ∧ B=0 then T else 0
  have sumTop : (∑ g ∈ D, top g)=((D.filter (fun g ↦ A g=0 ∧ B=0)).card:ℂ)*T := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact (Finset.sum_filter ..).symm
  rw [Finset.sum_comm,←sumTop,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _g ∈ D, (2*Real.sqrt (residueSize k)+2) := Finset.sum_le_sum fun g hg ↦
      quadricConic_punctured_bound ψ hψ hchar hK (m g) μ (A g) B C (hm g hg) hμ
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

/-- The coefficient of the radial coordinate is evaluated at the original
tangential and normal frequencies of the two shifted cubics. -/
def quadricConicRadialFrequency (F : Poly k (N+3)) (b : Poly k 2)
    (h w : Vec k (N+3)) (u μ : k) (g : Vec k 2) : k :=
  let q := quadricZeroLineDirection N g
  u*μ*eval q F/eval g b+dot w q+u*eval h (quadricZeroLineMixedPolynomial F q)

def quadricConicDirections (b : Poly k 2) : Finset (Point k 2) :=
  ({γ : Point k 2 | eval γ.rep b≠0} : Set (Point k 2)).toFinite.toFinset

/-- This counts radial lines on which both original linear twists vanish. -/
def quadricConicTopDirections (F : Poly k (N+3)) (b : Poly k 2)
    (h w : Vec k (N+3)) (u μ : k) : Finset (Point k 2) :=
  (quadricConicDirections b).filter fun γ ↦
    quadricConicRadialFrequency F b h w u μ γ.rep=0 ∧ -(dot w h+2*u*eval h F)=0

theorem quadricConic_directions_card (b : Poly k 2) :
    (quadricConicDirections b).card ≤ Fintype.card k+1 := by
  classical
  let _ := Fintype.ofFinite (Point k 2)
  have pts := Projectivization.card_of_finrank_two k (Vec k 2) (by simp)
  exact (Finset.card_le_univ _).trans_eq (by simpa only [Nat.card_eq_fintype_card] using pts)

theorem quadricZeroCentre_rankOne_surface_conic_bound [NeZero (2:k)]
    (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (w₀ : Vec k N) (b : Poly k 2) (quad : b.IsHomogeneous 2)
    (repr : ∀ i, quadricZeroCentreRestriction B i=w₀ i • b)
    (d v : Vec k N) (p l : Vec k 3) (ψ : AddChar k ℂ) (hψ : ψ≠1) (hchar : ringChar k≠2)
    (hK : ∀ z : k, z≠0 → ‖kloostermanSum ψ 1 z‖ ≤ 2*Real.sqrt (residueSize k))
    (u μ : k) (unit : μ≠0) (out : v+u • quadricZeroCentreShift M B d p=(-u*μ) • w₀) :
    let h := Fin.append d p
    let w := Fin.append v l
    ‖(∑ ρ ∈ quadricZeroCentreRatios k,
        ∑ z ∈ Finset.univ.filter (fun z : Vec k 2 ↦ (z,ρ)∈quadricZeroCentreSurface b μ),
          ψ (quadricZeroCentrePairPhase M B C d v p l u ρ z 0)) -
      ((quadricConicTopDirections F b h w u μ).card:ℂ)*((Fintype.card k:ℂ)*ψ (u*eval h F))‖ ≤
      (quadricConicDirections b).card*(2*Real.sqrt (residueSize k)+2) := by
  intro h w
  let D := quadricConicDirections b
  let m (γ : Point k 2) := eval γ.rep b
  let A (γ : Point k 2) := quadricConicRadialFrequency F b h w u μ γ.rep
  let L := -(dot w h+2*u*eval h F)
  let c := u*eval h F
  have same (ρ : k) (hρ : ρ∈quadricZeroCentreRatios k) :
      (∑ z ∈ Finset.univ.filter (fun z : Vec k 2 ↦ (z,ρ)∈quadricZeroCentreSurface b μ),
        ψ (quadricZeroCentrePairPhase M B C d v p l u ρ z 0)) =
        ∑ γ ∈ D, quadricConicFibreSum ψ (m γ) μ (A γ) L c ρ := by
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp hρ).2
    have ea := quadricZeroCentre_rankOne_ratio_conics F cubic M sym B hom C model w₀ b quad repr
      d v p l ψ u μ ρ unit n0 n1 out
    simpa only [quadricConicFibreSum,quadricConicDirections,quadricConicRadialFrequency,
      D,m,A,L,c,h,w,neg_mul,sub_eq_add_neg] using ea
  rw [Finset.sum_congr rfl same]
  exact quadricConic_direction_sum D m A μ L c unit (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mp hγ)
    ψ hψ hchar hK

/-- The normalized fixed-u row for the actual two endpoint opens. Off the
output line it vanishes. On a nonzero compatible level its main term
retains the exact number of simultaneous zero radial and ratio twists. -/
theorem quadricZeroCentre_rankOne_fixedU_conic_bound [NeZero (2:k)] (F : Poly k (N+3))
    (cubic : F.IsHomogeneous 3) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (rank : finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))=1)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) :
    let Q := quadricZeroCentreRestriction B
    ∃ (j : Fin N) (w₀ : Vec k N), Q j≠0 ∧ w₀ j=1 ∧ (∀ i, Q i=w₀ i • Q j) ∧
      ∀ (d v : Vec k N) (p l : Vec k 3), p 0≠0 → ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
      (∀ z : k, z≠0 → ‖kloostermanSum ψ 1 z‖ ≤ 2*Real.sqrt (residueSize k)) →
      ∀ u : k, u≠0 →
      let V := v+u • quadricZeroCentreShift M B d p
      let μ := -(V j)/u
      let h := Fin.append d p
      let w := Fin.append v l
      let row := quadricZeroCentreFixedUSum M B C d v p l ψ u
        (quadricZeroCentreEndpointMask {t : Vec k 3 | t 0≠0} p)
      let top := ((quadricConicTopDirections F (Q j) h w u μ).card:ℂ)*((Fintype.card k:ℂ)*ψ (u*eval h F))
      (V ≠ V j • w₀ → row=0) ∧ (V=V j • w₀ → V≠0 →
        ‖row-((Fintype.card k:ℂ)^N/(Fintype.card k:ℂ)^2)*top‖ ≤
          ((Fintype.card k:ℝ)^N/(Fintype.card k:ℝ)^2)*
            ((quadricConicDirections (Q j)).card*(2*Real.sqrt (residueSize k)+2))) := by
  intro Q
  obtain ⟨j,w₀,nj,wj,repr,all⟩ := quadricZeroCentre_rankOne_surface_fixedU M sym B hom rank
  refine ⟨j,w₀,nj,wj,repr,?_⟩
  intro d v p l hp ψ hψ hchar hK u hu V μ h w row top
  obtain ⟨off,on⟩ := all C d v p l hp ψ hψ u hu
  refine ⟨off,?_⟩
  intro hit nz
  obtain ⟨muUnit,value⟩ := on hit
  have out : V=(-u*μ) • w₀ := by
    rw [show -u*μ=V j from by dsimp only [μ]; field_simp [hu]]
    exact hit
  have bound := quadricZeroCentre_rankOne_surface_conic_bound F cubic M sym B hom C model w₀ (Q j)
    (homogeneous_linearPullback _ (hom j)) repr d v p l ψ hψ hchar hK u μ (muUnit nz) out
  have phase (ρ : k) (z : Vec k 2) := (quadricZeroCentre_pairPhase_normal_twists M B C d v p l hp u ρ z).symm
  have changePhase :
      row=((Fintype.card k:ℂ)^N/(Fintype.card k:ℂ)^2)*
        ∑ ρ ∈ quadricZeroCentreRatios k, ∑ z ∈ Finset.univ.filter (fun z ↦ (z,ρ)∈quadricZeroCentreSurface (Q j) μ),
          ψ (quadricZeroCentrePairPhase M B C d v p l u ρ z 0) := by
    refine value.trans (congrArg _ (Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun z _ ↦ congrArg ψ (phase ρ z)))
  rw [changePhase,←mul_sub,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

end DimensionGrowth
