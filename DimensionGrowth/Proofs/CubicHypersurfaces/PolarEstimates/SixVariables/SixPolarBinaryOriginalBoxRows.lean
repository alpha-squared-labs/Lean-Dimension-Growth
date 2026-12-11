/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryResidueModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryCorrelationRows
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointCubicZeroBlock
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier

/-! The actual five-polar mask in a residual binary presentation is the
complement of one ground subspace of codimension at least two. The full
correlation table lifts on this mask to all original shifts and frequencies. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel

/-- The local input on ten original residue coordinates. A single binary
frame fixes both endpoint masks, independently of the additive character. -/
@[expose] def BinaryTableRows (table : List (ℝ × ℕ)) : Prop :=
    ∃ (C : ℝ) (B p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (M : SixPolarBinaryModel k) (F : Poly k 10) (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))), M.factor≠0 →
      F.IsHomogeneous 3 → geomNormal F 4 6 (fun N ↦ N.genericallyFinite) →
      (∀ a w x,eval (e.symm (a,Fin.append w x)) F=dot a (M.ternary.mapValue x)+M.tailValue w x) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun s : Vec k (10+10) ↦
        correlationFT ψ (centered F {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0})
          (front s) (back s)) table B C

/-- Any complete finite-field row table passing the fifth-scale exponent
test suffices for the number-field argument. -/
@[expose] def BinaryCorrelationEstimate : Prop :=
  ∃ table : List (ℝ × ℕ), (∀ a∈table,6*a.1-a.2≤34) ∧ BinaryTableRows table

theorem binaryCorrelationEstimate_of_topDegreeTwists (top : Claim.topDegreeTwists) : BinaryCorrelationEstimate :=
  ⟨binaryCorrelationTable,binaryCorrelationTable_fifth,centeredCorrelation_allRows top⟩

private theorem completeCorrelationRows (n b : ℕ) (table : List (ℝ × ℕ)) : ∃ d : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (Q : Vec k n →ₗ[k] Vec k 10), Function.Surjective Q → ∀ (g : Vec k 10 → ℂ) (ψ : AddChar k ℂ),ψ≠1 →
    ∀ (C : ℝ), 0≤C → rows (fun s ↦ correlationFT ψ g (front s) (back s)) table b C →
      rows (fun s ↦ correlationFT ψ (g ∘ Q) (front s) (back s))
        (quotientFrequencyTable (n-10) table) d C := by
  obtain ⟨d,_,lift⟩ := quotientFrequency_rows 10 n b
  refine ⟨d,?_⟩
  intro k _ _ Q onto g ψ nt C cp rows
  obtain ⟨R,right⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (x) : Q (R x)=x := DFunLike.congr_fun right x
  have count := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at count
  have rk : finrank k Q.ker=n-10 := by omega
  have hd {s t : ℕ} (x : Vec k s) (y : Vec k t) : front (Fin.append x y)=x := funext (Fin.append_left x y)
  have tl {s t : ℕ} (x : Vec k s) (y : Vec k t) : back (Fin.append x y)=y := funext (Fin.append_right x y)
  apply lift k Q (quotientFourierFrequency Q) onto C _ _ _ cp rows
  · intro h v
    have ev := correlationFT_surjectivePullback ψ nt Q R split g h (quotientFourierFrequency Q v)
    simp only [quotientFourierFrequency_section Q R split v,rk] at ev
    simpa only [hd,tl] using ev.1 trivial
  · intro h l off
    simpa only [hd,tl] using (correlationFT_surjectivePullback ψ nt Q R split g h l).2 (fun e ↦ off ⟨_,e⟩)

/-- On the ground grid the five polar equations cut out a single subspace.
Its codimension pays for the original integral residues removed by the mask. -/
theorem originalBoxRows_of_rows {table : List (ℝ × ℕ)} (localTable : BinaryTableRows table) (n : ℕ) :
    ∃ (C : ℝ) (b p : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (F : Poly k n),residuePlanePair F →
    ∃ W : Submodule k (Vec k n),finrank k W+2≤n ∧
      (∃ (Q : Vec k n →ₗ[k] Vec k 10) (P : Endpoint k 10 6 4) (u : Fin 5 → Vec k 10),
        Function.Surjective Q ∧ F=linearPullback Q P.F ∧
        P.openSet={x | ∃ i,eval x (geometric (polar P.F (u i)))≠0} ∧
        ∀ x, x∉W ↔ geomGrid P.openSet (Q x)) ∧
      ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun s : Vec k (n+n) ↦
        correlationFT ψ (centered F (W : Set (Vec k n))ᶜ) (front s) (back s))
        (quotientFrequencyTable (n-10) table) b C := by
  obtain ⟨C,c,p,cp,localRows⟩ := localTable
  obtain ⟨b,lift⟩ := completeCorrelationRows n c table
  refine ⟨C,b,max 2 p,cp,?_⟩
  intro k _ _ high F ⟨Q,E,indep,onto,pull,gen,V,I,J,sing,core,hull,ri,rj⟩
  have odd : ringChar k≠2 := ((le_max_left ..).trans_lt high).ne'
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨P,e,M,pF,_,_,_,mask,_,_,active,form,grid⟩ := sixQuaternary_binaryModelOfPlanePair E indep gen V sing I J core hull ri rj
  let π := ((LinearMap.funLeft k k (Fin.natAdd 2 : Fin 3 → Fin (2+3))).comp
    ((LinearMap.snd k (Vec k 5) (Vec k (2+3))).comp e.toLinearMap)).comp Q
  have surπ : Function.Surjective π := by
    intro x
    obtain ⟨z,hz⟩ := onto (e.symm (0,Fin.append 0 x))
    refine ⟨z,?_⟩
    change back (m:=2) (e (Q z)).2=x
    rw [hz,e.apply_symm_apply]
    exact funext (Fin.append_right 0 x)
  obtain ⟨v,line⟩ := fiveTernary_zeroFibre M.ternary (by decide)
  let W := (k ∙ v).comap π
  have cut (x) : x∈W ↔ M.ternary.mapValue (back (m:=2) (e (Q x)).2)=0 := by
    exact ((Set.ext_iff.mp line) (π x)).symm
  have rank := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surπ,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have size := quotientComap_finrank π surπ (k ∙ v)
  have axis : finrank k (k ∙ v)≤1 := (finrank_span_le_card _).trans (by simp)
  have eq : F=linearPullback Q P.F := pF ▸ pull
  refine ⟨W,show finrank k ((k ∙ v).comap π)+2≤n from by omega,
    ⟨Q,P,fun i ↦ e.symm (Pi.single i 1,0),onto,eq,pF ▸ mask,fun x ↦ (not_congr (cut x)).trans (grid (Q x)).symm⟩,?_⟩
  intro ψ nt
  have hom : P.F.IsHomogeneous 3 := IsHomogeneous.of_map φ.injective (endpoint_geometricHomogeneous P)
  have model : geomNormal P.F 4 6 (fun N ↦ N.genericallyFinite) := pF ▸
    ⟨endpointNormalForms E indep,⟨E.frame.toLinearMap,E.frame.surjective,E.eqn⟩,gen⟩
  let S := {y | M.ternary.mapValue (back (m:=2) (e y).2)≠0}
  have source := localRows k ((le_max_right ..).trans_lt high) M P.F e active hom model form ψ nt
  have val : centered F (W : Set (Vec k n))ᶜ=(centered P.F S) ∘ Q := by
    funext x
    have mem : x∈(W : Set (Vec k n))ᶜ ↔ Q x∈S := not_congr (cut x)
    by_cases on : Q x∈S <;> simp only [centered,Function.comp_apply,eq,eval_linearPullback,mem,on,ite_true,ite_false]
  rw [val]
  exact lift k Q onto (centered P.F S) ψ nt C cp.le source

theorem originalBoxRows (top : Claim.topDegreeTwists) (n : ℕ) :
    ∃ (C : ℝ) (b p : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
    ∀ (F : Poly k n),residuePlanePair F →
    ∃ W : Submodule k (Vec k n),finrank k W+2≤n ∧
      (∃ (Q : Vec k n →ₗ[k] Vec k 10) (P : Endpoint k 10 6 4) (u : Fin 5 → Vec k 10),
        Function.Surjective Q ∧ F=linearPullback Q P.F ∧
        P.openSet={x | ∃ i,eval x (geometric (polar P.F (u i)))≠0} ∧
        ∀ x, x∉W ↔ geomGrid P.openSet (Q x)) ∧
      ∀ (ψ : AddChar k ℂ), ψ≠1 → rows (fun s : Vec k (n+n) ↦
        correlationFT ψ (centered F (W : Set (Vec k n))ᶜ) (front s) (back s))
        (quotientFrequencyTable (n-10) binaryCorrelationTable) b C :=
  originalBoxRows_of_rows (centeredCorrelation_allRows top) n

end DimensionGrowth.SixPolarBinaryModel
