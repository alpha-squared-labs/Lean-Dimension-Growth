/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFiveOpenSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSharpBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineSplitNonopposite
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineConjugateMask
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseNonoppositeRows

/-! The four original `Claim.singleLineSmallFibers` nonopposite rows for five outputs. Both retained
endpoints use the complement of the same descended union of planes. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SingleLineFive
open EllipticArtinSchreier

theorem effectiveRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) : SingleLineEffectiveNonoppositeRows 5 := by
  let H := base.withGeometricRanks ι
  obtain ⟨a,mask⟩ := singleLine_conjugateEndpoint 9 5
  obtain ⟨b,C,pos,dimBounds⟩ := singleLine_pairDimensionBounds 5 a (by decide)
  obtain ⟨d,p,top⟩ := sixthRankSupport H fourier (geometricRanks_fibre base ι) a
  obtain ⟨r,T,pt,amp⟩ := orth (9+a)
  let B := 19+b+d
  let A := max C T
  refine ⟨max p r,9+(3*2^9)*(9+(9+1)+1),18+Fintype.card (Fin 4)*(18+B)+Fintype.card (Fin 4),
    finiteSupportTable (singleLinePairRow 5),A,pos.le.trans (le_max_left ..),?_,?_⟩
  · intro v hv
    have h := singleLinePairRow_fifth (f:=5) (by decide) (by decide) v hv
    norm_num at h ⊢
    exact h
  rintro k _ _ F high geo ⟨M,⟨J,onto,form⟩,line,gen,small⟩
  let K := Alg k
  have odd : ringChar k≠2 := by omega
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero odd)⟩
  let e := LinearEquiv.ofBijective J ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr onto,onto⟩
  obtain ⟨E,hF,_,hH,hG,cx,_,active,cut,del,planes,_,cover,_⟩ :=
    mask k F M e geo.1 (by decide) form line gen small
  have ind : LinearIndependent K E.H := hH ▸ M.independent
  have same : endpointNormalForms E ind=M := by cases M; simp_all [endpointNormalForms]
  have closed := finiteSubspaceUnion_algebraic planes cover
  obtain ⟨Z₂,Z₃,c₂,c₃,d₂,d₃,three⟩ := dimBounds k E ind (same ▸ line) (same ▸ gen) (same ▸ small)
    (same ▸ active) odd cx
  refine ⟨E.openSetᶜ,del,cut,?_⟩
  intro ψ nt
  obtain ⟨Z,c₆,d₆,off⟩ := top k (by omega) E ind (same ▸ line) (same ▸ gen) (same ▸ small) (same ▸ active) cx ψ nt
  let U : Fin 4 → Set (Vec K 18) := ![Set.univ,Z₂,Z₃,Z]
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have maskEq : {x : Vec k 9 | ¬geomGrid E.openSetᶜ x}={x | geomGrid E.openSet x} := by ext x;simp [geomGrid]
  rw [maskEq,←hF]
  apply rows_of_finiteSupports (b:=B) (singleLinePairRow 5) U _ A
  · intro i;fin_cases i <;> decide
  · intro i
    fin_cases i
    · let whole : Chart K 18 := ⟨[],[]⟩
      exact ⟨by dsimp [B];omega,[whole],by simp [B];omega,by simp [whole,Chart.bounded],by simp [U,whole,Chart.carrier]⟩
    · exact c₂.enlarge (by dsimp [B];omega)
    · exact c₃.enlarge (by dsimp [B];omega)
    · exact c₆.enlarge (by dsimp [B];omega)
  · intro i
    fin_cases i
    · exact Or.inr ⟨by decide,by simp [U,singleLinePairRow,affineDim_univ]⟩
    · exact d₂
    · exact d₃
    · exact d₆
  intro y
  let h := front (n:=9) y
  let l := back (m:=9) y
  have join : Fin.append h l=y := Fin.append_castAdd_natAdd
  have estimates := three ψ nt h l
  rw [join] at estimates
  by_cases zero : h=0
  · exact ⟨0,Set.mem_univ _,by simp only [show front (n:=9) y=0 from zero,ite_true,norm_zero]
                               exact mul_nonneg (pos.le.trans (le_max_left ..)) (Real.rpow_nonneg qp.le _)⟩
  have transform : (if front y=0 then 0 else scalarPiece ψ E.F {x | geomGrid E.openSet x}
      (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y))=E.original ψ h l true := by
    rw [ite_eq_right_of_eq_false _ _ (eq_false zero),original_pair_scalarPiece]
  rw [transform]
  have enlarge (i : ℕ) (est : ‖E.original ψ h l true‖≤C*q^i) : ‖E.original ψ h l true‖≤A*q^(i:ℝ) := by
    rw [Real.rpow_natCast]
    exact est.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qp.le i))
  by_cases last : geomGrid Z y
  · exact ⟨3,last,by convert enlarge 6 estimates.1 using 2; norm_num [singleLinePairRow,q]⟩
  by_cases big : geomGrid Z₃ y
  · have smallDim : dimAtMost ((E.reduced h l true).domain 0) 3 := dimAtMost_subset
        (singleLine_pairedDomain_subset E ind (same ▸ active) h l)
        (quaternaryEndpoints_singleLine _ (same ▸ line) (same ▸ small) _ _).1
    have highRanks (i : ℕ) (hi : 5 < i) : H.rank (E.reduced h l true) ψ 0 i=0 := by
      by_cases late : 6 < i
      · exact E.geometricRanks_reduced_above_dimension h l true ⟨a,cx⟩ base odd ι ψ smallDim late
      obtain rfl : i=6 := by omega
      by_cases low : dimAtMost ((E.reduced h l true).domain 0) 2
      · exact E.geometricRanks_reduced_above_dimension h l true ⟨a,cx⟩ base odd ι ψ low (by decide)
      exact off h l (by simpa using (attainedDimension (j:=2) smallDim low).2) (join ▸ last)
    have half := amp k (by omega) 9 5 4 E (by omega) (cx.enlarge (by omega)) closed ψ h l true 5 nt highRanks
    refine ⟨2,big,?_⟩
    change ‖E.original ψ h l true‖ ≤ A*q^(singleLinePairRow 5 2).1
    convert half.trans (mul_le_mul_of_nonneg_right (le_max_right C T) (Real.rpow_nonneg qp.le _)) using 2
    norm_num [singleLinePairRow,q]
  by_cases mid : geomGrid Z₂ y
  · exact ⟨1,mid,by convert enlarge 5 (estimates.2.1 big) using 2; norm_num [singleLinePairRow,q]⟩
  have out : ¬geomGrid (Z₂∪Z₃) y := fun h ↦ h.elim mid big
  exact ⟨0,Set.mem_univ _,by convert enlarge 4 (estimates.2.2 out) using 2; norm_num [singleLinePairRow,q]⟩

end DimensionGrowth.SingleLineFive
