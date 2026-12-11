/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryNarrowRegularRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeFiniteRows
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOriginalRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback

/-! Single, nonopposite and unmasked opposite estimates in all widths m ≥ 7 in `Claim.largeTernaryBlock`.
The single transform and the nonopposite sum use exactly the same
coordinate and both original endpoints, for every vertex dimension. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

private theorem splitResidueRows (m : ℕ) (hm : 7 ≤ m)
    (centre : Claim.regularTernaryCentre referenceEtale) (projection : Claim.projectScalarStrata) :
    ∃ (A b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → 3<Fintype.card k → ∀ (G : Poly k (m+3)), G.IsHomogeneous 3 → effective G=m+3 →
      ∀ (M : Mat k m), M.IsSymm → M.det≠0 → ∀ (B : Fin m → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (c : Poly k 3), c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → let y := fun z : Vec k (m+3) ↦ back (m:=m) z 0
      fitsFifth (fun z ↦ scalarPiece ψ G {x | y x≠0} (fun _ _ a b ↦ a*b*(a+b)≠0) (front z) (back z)) A b := by
  by_cases ten : 10 ≤ m
  · obtain ⟨b,high⟩ := quadricHighRank_original_fitsFifth m (by omega)
    refine ⟨33,b,3,?_⟩
    intro k _ _ _ _ _ q G gh eff M sym det B bh ind c _ form ψ nt y
    have full : m+19≤3*M.rank := by rw [rank_of_det_ne_zero det,Fintype.card_fin]; omega
    simpa only [y,Nat.cast_ofNat,Set.notMem_empty,ite_false] using
      high k q G gh eff M sym full B bh (by omega) (Or.inl ind) (fun z ↦ eval z c) form ψ nt ∅
  obtain ⟨b,zero⟩ := splitZeroRows m (by omega)
  obtain ⟨A,d,p,regular⟩ := largeTernary_narrowRegularRows m hm (by omega) centre projection
  refine ⟨7+A,b+d,p,?_⟩
  intro k _ _ _ _ hp q G gh eff M sym det B bh ind c ch form ψ nt y
  have first := zero k q G gh eff M sym B bh ind (fun z ↦ eval z c) form ψ nt
  have second := regular k hp ψ nt G gh M sym det B bh c ch form
  have total := fitsFifth_add (by norm_num : (0:ℝ)≤7) (Nat.cast_nonneg A) first second
  rw [Nat.cast_add,Nat.cast_ofNat]
  convert total using 2
  rename_i z
  let h := front (m:=m+3) (n:=m+3) z
  let w := back (m:=m+3) (n:=m+3) z
  change scalarPiece ψ G _ _ h w=scalarPiece ψ G _ (largeTernaryZeroScalars y) h w+
    scalarPiece ψ G _ (largeTernaryRegularScalars y) h w
  have linear (x : Vec k (m+3)) (r : k) : y (x+r • h)=y x+r*y h := rfl
  unfold scalarPiece
  rw [←mul_add,←Finset.sum_add_distrib]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold phaseSum
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Set.mem_ofPred_eq,largeTernaryZeroScalars,largeTernaryRegularScalars,linear]
  by_cases eq : y x+(r/(a+r))*y h=0 <;> simp [eq] <;> rfl

/-- In arbitrary original coordinates, one surjection gives the single
transform and the whole nonopposite scalar table. The unmasked opposite
table holds on the same grid away from vertex displacements. All
constants are independent of the field, the cubic and its presentation. -/
theorem largeTernary_residueRows_of_inputs (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (m n : ℕ) (hm : 7 ≤ m) :
    ∃ A b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k n), geoForm 3 F → effective F=m+3 → ternaryBlock F m false →
      ∃ L : Vec k n →ₗ[k] Vec k (m+3), Function.Surjective L ∧ vertex F=L.ker ∧
        let y := fun z : Vec k n ↦ back (m:=m) (n:=3) (L z) 0
        let S := {x | y x≠0}
        ∀ (ψ : AddChar k ℂ), ψ≠1 →
        (∀ w, (¬(∀ v∈L.ker,dot w v=0) → singleFT ψ (centered F S) w=0) ∧
          ‖singleFT ψ (centered F S) w‖≤residueSize k^(((n-(m+3):ℕ):ℝ)+m/2+3)) ∧
        fitsFifth (fun z ↦ scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) A b ∧
        fitsFifth (fun z ↦ if front z∈vertex F then 0 else scalarPiece ψ F Set.univ
          (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b := by
  obtain ⟨A,b,p,nonopp⟩ := splitResidueRows m hm centre projection
  obtain ⟨b',lift⟩ := fitsFifth_scalarPiece_surjectivePullback (m+3) n b
  obtain ⟨d,opp⟩ := largeTernary_opposite_original_fitsFifth m n (by omega)
  refine ⟨A,max b' d,max 3 p,?_⟩
  intro k _ _ hp F geo eff shape
  have char : 3<ringChar k := (le_max_left ..).trans_lt hp
  have q : 3<Fintype.card k := char.trans_le (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have nz (i : ℕ) (pos : 0 < i) (small : i ≤ 3) : (i:k)≠0 := fun van ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp van))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  obtain ⟨G,L,J,M,B,c,right,poly,g,full,sym,det,bh,ch,ind,form⟩ := largeTernary_residueFrame q.le geo eff shape
  have sur : Function.Surjective L := fun x ↦ ⟨J x,right x⟩
  refine ⟨L,sur,surjectiveQuotient_vertex_of_effective L sur G poly eff,?_⟩
  intro y S ψ nt
  have nullity := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at nullity
  have ker : finrank k L.ker=n-(m+3) := by omega
  refine ⟨fun w ↦ ?_,?_,(opp k F ψ char geo nt eff shape).enlarge (le_max_right ..)⟩
  · rw [←ker]
    exact largeTernary_singleTransform_pullback F G L J right poly M sym det B (fun t ↦ eval t c)
      form ψ nt (by omega) w
  · let O := {z : Vec k (m+3) | back (m:=m) z 0≠0}
    let keep := fun (_ _ : Vec k (m+3)) (a r : k) ↦ a*r*(a+r)≠0
    have base := nonopp k ((le_max_right ..).trans_lt hp) q G g.1 full M sym det B bh ind c ch form ψ nt
    have off := lift k L sur ψ nt G O ∅ keep A (Nat.cast_nonneg _) (by simpa [O,keep] using base)
    change fitsFifth (fun z ↦ scalarPiece ψ F (L ⁻¹' O) _ (front z) (back z)) _ _
    simpa only [Set.notMem_empty,ite_false,←poly,keep] using off.enlarge (le_max_left b' d)

/-- The complete residue rows using the reference `Claim.regularTernaryCentre` and PROJ theorems. -/
theorem largeTernary_residueRows (m n : ℕ) (hm : 7 ≤ m) :
    ∃ A b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k n), geoForm 3 F → effective F=m+3 → ternaryBlock F m false →
      ∃ L : Vec k n →ₗ[k] Vec k (m+3), Function.Surjective L ∧ vertex F=L.ker ∧
        let y := fun z : Vec k n ↦ back (m:=m) (n:=3) (L z) 0
        let S := {x | y x≠0}
        ∀ (ψ : AddChar k ℂ), ψ≠1 →
        (∀ w, (¬(∀ v∈L.ker,dot w v=0) → singleFT ψ (centered F S) w=0) ∧
          ‖singleFT ψ (centered F S) w‖≤residueSize k^(((n-(m+3):ℕ):ℝ)+m/2+3)) ∧
        fitsFifth (fun z ↦ scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) A b ∧
        fitsFifth (fun z ↦ if front z∈vertex F then 0 else scalarPiece ψ F Set.univ
          (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b :=
  largeTernary_residueRows_of_inputs RegularTernaryCentre.referenceEtale_regularTernaryCentre projectScalarStrata m n hm

/-- The same estimates restricted to widths at least nine. -/
theorem largeTernary_wideResidueRows (m n : ℕ) (hm : 9 ≤ m) :
    ∃ A b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (F : Poly k n), geoForm 3 F → effective F=m+3 → ternaryBlock F m false →
      ∃ L : Vec k n →ₗ[k] Vec k (m+3), Function.Surjective L ∧ vertex F=L.ker ∧
        let y := fun z : Vec k n ↦ back (m:=m) (n:=3) (L z) 0
        let S := {x | y x≠0}
        ∀ (ψ : AddChar k ℂ), ψ≠1 →
        (∀ w, (¬(∀ v∈L.ker,dot w v=0) → singleFT ψ (centered F S) w=0) ∧
          ‖singleFT ψ (centered F S) w‖≤residueSize k^(((n-(m+3):ℕ):ℝ)+m/2+3)) ∧
        fitsFifth (fun z ↦ scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) A b ∧
        fitsFifth (fun z ↦ if front z∈vertex F then 0 else scalarPiece ψ F Set.univ
          (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b :=
  largeTernary_residueRows m n (by omega)

end DimensionGrowth
