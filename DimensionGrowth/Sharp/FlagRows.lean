/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagBoxCorrelation
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagPrimeRows
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleShiftGrid
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.OrdinaryOpenCutoff
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.NumberTheory.LegendreSymbol.Complex

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagOrdinaryAverage
public import DimensionGrowth.Sharp.FlagLocalPrime
public import DimensionGrowth.Sharp.StrictDirections
import Mathlib.Tactic

/-! Exact endpoint. Adapted from PositiveFlagOrdinaryAverage. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpFlag

theorem shortBox 
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A C : ℝ) (hc : 1 ≤ C) :
    ∃ c > (0:ℝ), ∀ (s : ℕ) (B : ℝ) (Q : Poly (𝓞 K) n) (H : Submodule K (Vec K n)),
      2 ≤ B → PositiveFlagBox Q H s B A →
      let g := map (algebraMap (𝓞 K) K) Q
      let E := sectionVertexSpace g H
      shortFree g B → ∀ U : Submodule K (Vec K n), U ≤ E → finrank K U=2 →
        relMinimum U 2 ≤ C*B^(1/5:ℝ) → CardBound (zeroBox g B) (c*B^((n:ℝ)-2+0)) := by
  obtain ⟨c,cp,count⟩ := Result.cubicTwoDirections K n C 1 hc one_pos (by omega)
  refine ⟨c,cp,?_⟩
  intro s B Q H big data g E free U inside dim outer
  have normal : ¬singularCodim g 1 := by
    rintro ⟨u,hu,du⟩
    obtain ⟨v,hv,dv⟩ := data.cod
    have eq : u=v := by exact_mod_cast hu.symm.trans hv
    omega
  have cap : coeffHeight g ≤ C*B^C := data.low.trans <|
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (19/25:ℝ) ≤ C)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hc)
  rw [add_zero]
  exact count g H E B data.geo normal big cap data.invariant free (Or.inr ⟨U,inside,dim,outer⟩)

structure PrimeBox {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (B A W C Cₗ : ℝ) (b p₀ : ℕ)
    (I J : Ideal (𝓞 K)) : Prop where
  small : I ∈ primeDyad K (B^(4/5:ℝ))
  degreeOne : I.absNorm.Prime
  polynomial : map (Ideal.Quotient.mk I) F ≠ 0
  large : J ∈ primeDyad K (B^(6/5:ℝ))
  distinct : J ≠ I
  count : let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
          CardBound {h ∈ shiftPool (K:=K) n I B | inReduction E J h} (C*(B^(1/5:ℝ))^n/B^(6/5:ℝ))
  reduction : positiveFlagReductionAt F H p₀ J
  geometry : positiveFlagGeometryAt F H J
  vertex : sectionVertexReductionAt F H J
  rows : positiveFlagLocalRowsAt F H J Cₗ b

theorem primeRows (opposite : Claim.fullOppositeRows) (n s : ℕ) (large : 9 ≤ s) :
    ∃ d c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n))
      (B A W C Cₗ : ℝ) (b : ℕ) (I J : Ideal (𝓞 K)), PositiveFlagBox F H s B A →
      PrimeBox F H B A W C Cₗ b 3 I J →
      ∀ (k : Type) [Field k] [Fintype k] (φ : 𝓞 K →+* k), RingHom.ker φ=J → ∀ ψ : AddChar k ℂ, ψ≠1 →
        let G := map φ F
        let r := (algebraMap k (Alg k)).comp φ
        let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
        let V := integralPlaneReduction E r
        let T := {h : Vec (Alg k) n | h∉V ∧ (hessian (geometric G) h).rank ≤ 2}
        (∀ h : Vec (𝓞 K) n, inReduction E J h ↔ geomGrid (V:Set _) (φ ∘ h)) ∧
        complexity T c ∧ codimAtLeast T 5 ∧
        ∃ O : Set (Vec (Alg k) n), admissibleOpen (integralPlaneReduction H r) O b ∧
          fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (V:Set _) (front z) then 0 else
            scalarPiece ψ G {x | geomGrid O x} (fun _ _ a t ↦ a*t*(a+t) ≠ 0) (front z) (back z)) Cₗ b ∧
          fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (V:Set _) (front z) then 0 else
            scalarPiece ψ G Set.univ (fun _ _ a t ↦ t≠0 ∧ a = -t) (front z) (back z)) 2 d := by
  obtain ⟨d,full⟩ := positiveFlag_oppositeRows_original opposite n s large
  obtain ⟨c,locus⟩ := positiveFlag_lowHessian_original n s large
  refine ⟨d,c,?_⟩
  intro K _ _ F H B A W C Cₗ b I J data primes k _ _ φ res ψ nontriv G r E V T
  obtain ⟨char,geo,pos,ground,_⟩ := primes.reduction k φ res
  obtain ⟨rank,cod,_⟩ := primes.geometry k φ res
  obtain ⟨_,eqVertex,_,member⟩ := primes.vertex k φ res
  let H₀ := integralPlaneReduction H φ
  have flag : positiveBinaryFlag (geometric G) (baseSpace H₀) := ground.symm ▸ pos
  have vEq : V = sectionVertexSpace (geometric G) (baseSpace H₀) := ground.symm ▸ eqVertex
  have eff := rank.trans data.rank
  have dims := locus k G char geo eff cod H₀ flag
  have row := full k G ψ char nontriv geo eff cod H₀ flag
  obtain ⟨O,openSet,nonopp⟩ := primes.rows k φ res ψ nontriv
  refine ⟨fun h ↦ ?_,?_,?_,O,openSet,nonopp,?_⟩
  · change inReduction E J h ↔ r ∘ h ∈ V
    rw [show V=sectionVertexSpace (geometric G) (integralPlaneReduction H r) from eqVertex]
    exact member h
  · dsimp only [T]
    rw [vEq]
    exact dims.1
  · dsimp only [T]
    rw [vEq]
    exact dims.2
  · rw [vEq]
    exact row

theorem ordinaryAverages (opposite : Claim.fullOppositeRows)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (n s b : ℕ) (large : 9 ≤ s) (fit : s ≤ n) (Cₗ : ℝ) :
    ∃ W ≥ (1:ℝ), ∃ U ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2 ≤ B →
      ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (A C : ℝ), PositiveFlagBox F H s B A →
        ∀ (I J : Ideal (𝓞 K)) (p : PrimeBox F H B A W C Cₗ b 3 I J),
          ∀ δ ≥ (0:ℝ), positiveFlagOffVertexAverage F H I J B W U δ b p.large := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨u,w,W,_,hW,realWeight,cut⟩ := integralBasisCutoff basis
  obtain ⟨d,c,rows⟩ := primeRows opposite n s large
  obtain ⟨a,oneA,B₁,grid⟩ := fifthScaleShiftGrid K n c
  let M := max 0 Cₗ + 2
  have hM : 1 ≤ M := by dsimp only [M]; linarith [le_max_left 0 Cₗ]
  obtain ⟨U,B₂,hU,average⟩ := fifthScale_ordinaryOpenCutoff budget K n b d (by omega)
    basis u w realWeight W a M hW (zero_le_one.trans oneA) hM
  refine ⟨W,hW,U,hU,max B₁ B₂,?_⟩
  intro B high two F H A C data I J p δ loss
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp high
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let : J.IsMaximal := p.large.2.1.isMaximal p.large.1
  let _ := Ideal.Quotient.field J
  let _ := Ring.HasFiniteQuotients.finiteQuotient p.large.1
  let _ := Fintype.ofFinite (𝓞 K ⧸ J)
  let k := 𝓞 K ⧸ J
  let φ := Ideal.Quotient.mk J
  let r := (algebraMap k (Alg k)).comp φ
  let red := fun x : Vec (𝓞 K) n ↦ φ ∘ x
  let G := map φ F
  let E := sectionVertexSpace (map (algebraMap (𝓞 K) K) F) H
  let V := integralPlaneReduction E r
  let T := {h : Vec (Alg k) n | h∉V ∧ (hessian (geometric G) h).rank≤2}
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nontriv : ψ≠1 := by
    simpa only [AddChar.mulShift_one] using
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  obtain ⟨member,complexityT,codimT,O,adm,nonopp,full⟩ :=
    rows K F H B A W C Cₗ b I J data p k φ Ideal.mk_ker ψ nontriv
  obtain ⟨allShifts,strata⟩ := grid B h₁ I J p.small p.large p.distinct
  have lowShifts := strata T 5 complexityT codimT
  let t := B^((finrank ℚ K:ℝ)⁻¹)
  have ht : 0<t := Real.rpow_pos_of_pos bp _
  have volume : t^(finrank ℚ K)=B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  obtain ⟨finite,inner,outer⟩ := cut n t ht
  rw [volume] at inner outer
  have hom : G.IsHomogeneous 3 := (IsHomogeneous.of_map RingOfIntegers.coe_injective data.geo.1).map _
  obtain ⟨f,samples,support,_,ordinary⟩ := average B h₂ t ht volume finite outer I J p.small p.large
    p.distinct ψ nontriv F hom (integralPlaneReduction H r) O adm
  refine ⟨O,adm,cutoffProduct basis u t,f,cutoffProduct_unit basis (fun z ↦ (realWeight z).2) t,
    samples,fun x hx ↦ ?_,support,?_⟩
  · rw [samples,show cutoffProduct basis u t x=1 from inner x hx,one_mul]
  intro D subset off
  have outside (h) (hit : h∈D) : ¬geomGrid (V:Set _) (red h) := fun mem ↦ off h hit ((member h).mpr mem)
  let rank := fun h ↦ (hessian (geometric G) (extendVec (algebraMap k (Alg k)) (red h))).rank
  let L := B^(1/5:ℝ)
  have total : (D.card:ℝ) ≤ a*L^n := by
    simpa only [Set.ncard_coe_finset] using (allShifts.subset subset).2
  have lowSub : ((D.filter fun h ↦ rank h ≤ 2):Set _) ⊆
      {h ∈ shiftPool n I B | geomGrid T (red h)} := by
    intro h hit
    obtain ⟨mem,small⟩ := Finset.mem_filter.mp hit
    exact ⟨subset mem,outside h mem,small⟩
  have few : ((D.filter fun h ↦ rank h≤2).card:ℝ) ≤ a*L^(n-5) := by
    simpa only [Set.ncard_coe_finset] using (lowShifts.subset lowSub).2
  have width (h) (hit : h∈D) (i) : h i∈I ∧ integralWidth (h i:K) (M*B) := by
    have mem := subset hit
    exact ⟨mem.1 i,mem.2.1 i,fun v ↦ (mem.2.2 i v).trans (le_mul_of_one_le_left bp.le hM)⟩
  have corr := ordinary (V:Set _) D width outside total few Cₗ 2 (by norm_num [M]) nonopp full
  exact corr.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le bo (le_add_of_nonneg_right loss)) hU)

end DimensionGrowth.SharpFlag
