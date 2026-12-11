/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularNonopposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularOpposite
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! All three finite-field transforms in the original coordinates of `Claim.nineVariableRationalModel`.
The same residue-field surjection gives the deleted hyperplane at both
endpoints and the annihilator supporting the single transform. -/
public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.NineRegular

/-- The three original-coordinate estimates at any good residue field.
The complexity and character-sum constants precede all model data. -/
theorem originalRows (n : ℕ) (moment : Claim.twoOutputMoment := twoOutputMoment)
    (gauss : Claim.quadraticAndScalarSums := quadraticAndScalarSums_proved)
    (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (p₀ b C : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (F : Poly k n),geoForm 3 F → effective F=9 → ternaryBlock F 6 true →
    ∃ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)),
    admissibleOpen H O b ∧ codimAtLeast {h | (hessian (geometric F) h).rank≤2} 5 ∧
    ∀ ψ : AddChar k ℂ,ψ≠1 →
      (∀ l,let T := singleFT ψ (centered F {x | geomGrid O x}) l
        (¬(∀ v∈vertex F,dot l v=0) → T=0) ∧ ‖T‖≤residueSize k^(((n-9:ℕ):ℝ)+6)) ∧
      fitsFifth (fun z ↦ if front z∈vertex F then 0 else scalarPiece ψ F {x | geomGrid O x}
        (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b ∧
      fitsFifth (fun z ↦ if front z∈vertex F then 0 else scalarPiece ψ F Set.univ
        (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b := by
  obtain ⟨A,b,p,ordinary⟩ := nonopposite_rows moment projection
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 n b
  obtain ⟨e,opposite⟩ := originalOpposite_rows n gauss
  let q := max (n+11) (max d e)
  refine ⟨max 3 p,q,A,?_⟩
  intro k _ _ hp F geo eff shape
  have char : 3<ringChar k := (le_max_left ..).trans_lt hp
  have size : 3<Fintype.card k := char.trans_le (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have nz (i : ℕ) (pos : 0 < i) (small : i≤3) : (i:k)≠0 := fun van ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp van))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  obtain ⟨G,L,J,M,B,c,right,poly,g,_,sym,det,bh,ch,rank,binary,form⟩ :=
    largeTernary_residueFrameWithBinary size.le geo eff shape
  have sur : Function.Surjective L := fun x ↦ ⟨J x,right x⟩
  have ker := surjectiveQuotient_vertex_of_effective L sur G poly eff
  obtain ⟨H,O,adm,mask⟩ := largeTernary_admissibleMask L sur
  obtain ⟨opp,low,_⟩ := opposite k F char geo eff shape
  refine ⟨H,O,?_,low,?_⟩
  · obtain ⟨cx,planes,mark,len,dims,eq,stable⟩ := adm
    exact ⟨cx.enlarge (le_max_left ..),planes,mark,len.trans (le_max_left ..),dims,eq,stable⟩
  intro ψ nt
  let S := {z : Vec k (6+3) | back (m:=6) (n:=3) z 0≠0}
  have cut : {x : Vec k n | geomGrid O x}=L ⁻¹' S := mask
  have nullity := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at nullity
  have null : finrank k L.ker=n-9 := by omega
  refine ⟨fun l ↦ ?_,?_,(opp ψ nt).enlarge ((le_max_right ..).trans (le_max_right ..))⟩
  · rw [cut,ker]
    have result := largeTernary_singleTransform_pullback F G L J right poly M sym det B (fun z ↦ eval z c)
      form ψ nt (by omega) l
    simpa only [null,S,SetLike.mem_coe,Nat.cast_ofNat,show (6:ℝ)/2=(3:ℝ) by norm_num,add_assoc,show (3:ℝ)+3=6 by norm_num] using result
  · let keep := fun (_ _ : Vec k (6+3)) (a r : k) ↦ a*r*(a+r)≠0
    have base := ordinary k ((le_max_right ..).trans_lt hp) G g.1 M sym det B bh rank (binary rfl) c ch form ψ nt
    have raised := lift k L sur ψ nt G S ∅ keep A (Nat.cast_nonneg _) (by simpa [S,keep] using base)
    rw [cut]
    apply (raised.enlarge (show d≤q from (le_max_left d e).trans (le_max_right ..))).of_norm_le
    intro z
    simp only [Set.notMem_empty,ite_false,←poly,keep]
    split_ifs
    · exact norm_zero.trans_le (norm_nonneg _)
    · exact le_rfl

end DimensionGrowth.NineRegular
