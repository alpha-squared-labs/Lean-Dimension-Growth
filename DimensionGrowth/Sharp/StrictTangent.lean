/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.ShortTangentPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.RetainedPrimeCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedSurfaceReduction
import Mathlib.Tactic

/-! Exact endpoint. Adapted from RetainedPrimeCount. -/
@[expose] public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpCut

theorem polarPoints (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    {ζ : ℝ} (hz : 0 ≤ ζ) (small : ζ ≤ 3/22) :
    ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      g.totalDegree = 3 → smoothTop g →
      CardBound (trueShortTangentPoints f B (B^(3/22-ζ))) (C*B) := by
  let η : ℝ := 1/100
  have hη : 0 < η := by norm_num [η]
  obtain ⟨C,hC,count⟩ := curvesIn.trueShortTangent_count K η hη
  refine ⟨2*C,by positivity,?_⟩
  intro B hB f g deg smooth
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  refine (count B hB _ (Real.one_le_rpow one (by linarith : 0 ≤ 3/22-ζ)) f deg smooth).weaken ?_
  rw [← Real.rpow_mul_natCast bp.le,← Real.rpow_add bp]
  have exp : (3/22-ζ)*(3:ℝ)+(1/2+η) ≤ 1 := by norm_num [η];linarith
  have terms := (Real.rpow_le_rpow_of_exponent_le one exp).trans_eq (Real.rpow_one B)
  linarith [mul_le_mul_of_nonneg_left terms hC.le]

theorem tangentCount (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (K : Type) [Field K] [NumberField K] {ζ A : ℝ} (hz : 0 < ζ)
    (small : ζ ≤ 3/22) (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ᶠ B : ℝ in atTop, ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      g.totalDegree = 3 → smoothTop g → largeCoefficients g (B^A) →
      ∀ c : 𝓞 K, c ≠ 0 → ((Ideal.span {c}).absNorm:ℝ) ≤ B^A →
      let Z := {a : Vec (𝓞 K) 3 | eval a f = 0 ∧ ∀ i, integralWidth (a i:K) B}
      ∀ M : ℝ, 0 ≤ M →
      (∀ I ∈ degreeOnePrimes K (B^(9/22:ℝ)), c ∉ I →
        CardBound {a ∈ Z | retainedTangentAt I f a (B^(3/22-ζ))} M) →
      CardBound (zeroBox g B) (C*B + 2*M) := by
  obtain ⟨C,hC,polar⟩ := polarPoints curvesIn K hz.le small
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),retainedTangent_manyPrimes primes K hz small hA] with B big pool
  intro f g degree smooth coeff c nc size Z M hM perPrime
  let Q := degreeOnePrimes K (B^(9/22:ℝ))
  let Y := B^(3/22-ζ)
  let T := trueShortTangentPoints f B Y
  have short : CardBound T (C*B) := polar B big f degree smooth
  have finite : Z.Finite := (tangentDirections_card K (by linarith : 1 ≤ B)).1.subset fun _ h ↦ h.2
  let S := (finite.sdiff (t := T)).toFinset
  let keep (a : Vec (𝓞 K) 3) (I : Ideal (𝓞 K)) := c ∉ I ∧ (∃ j, eval a (pderiv j f) ∉ I) ∧
    ∀ y : Vec (𝓞 K) 3, (∀ i, integralWidth (y i:K) Y) → jetLinear f a y ∈ I → y = 0
  have deg : f.totalDegree ≤ 3 := by
    simpa only [g,totalDegree,support_map_of_injective f RingOfIntegers.coe_injective] using degree.le
  have half (a) (ha : a ∈ S) : Q.card ≤ 2*(Q.filter (keep a)).card := by
    have mem : a ∈ Z \ T := finite.sdiff.mem_toFinset.mp ha
    have noShort (y : Vec (𝓞 K) 3) (w : ∀ i, integralWidth (y i:K) Y)
        (zero : jetLinear f a y = 0) : y = 0 := by
      by_contra ne
      exact mem.2 ⟨mem.1.1,mem.1.2,y,ne,w,zero⟩
    exact pool.2 c nc size f deg coeff a mem.1.2 noShort
  have each (I) (hi : I ∈ Q) : ((S.filter (fun a ↦ keep a I)).card:ℝ) ≤ M := by
    by_cases good : c ∉ I
    · have cap := perPrime I hi good
      have sub : S.filter (fun a ↦ keep a I) ⊆ cap.1.toFinset := by
        intro a ha
        obtain ⟨mem,cond⟩ := Finset.mem_filter.mp ha
        exact cap.1.mem_toFinset.mpr ⟨(finite.sdiff.mem_toFinset.mp mem).1,cond.2⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans
        ((Set.ncard_eq_toFinset_card _ cap.1) ▸ cap.2)
    · have empty : S.filter (fun a ↦ keep a I) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun a _ h ↦ good h.1
      simpa [empty] using hM
  have count := retainedPrime_average S Q pool.1 keep half each
  have rest : CardBound (Z \ T) (2*M) :=
    ⟨finite.sdiff,by rwa [Set.ncard_eq_toFinset_card _ finite.sdiff]⟩
  have total := (short.union rest).subset (show Z ⊆ T ∪ (Z \ T) from fun x hx ↦
    (em (x ∈ T)).imp_right fun h ↦ ⟨hx,h⟩)
  let vec := fun a : Vec (𝓞 K) 3 ↦ fun i ↦ (a i:K)
  have image : CardBound (vec '' Z) (C*B+2*M) :=
    ⟨total.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le total.1)).trans total.2⟩
  apply image.subset
  rintro x ⟨wx,on⟩
  let a : Vec (𝓞 K) 3 := fun i ↦ ⟨x i,wx.1 i⟩
  refine ⟨a,⟨?_,fun i ↦ ⟨(a i).property,wx.2 i⟩⟩,rfl⟩
  apply RingOfIntegers.coe_injective (K := K)
  change (algebraMap (𝓞 K) K) (eval a f) = 0
  rw [MvPolynomial.map_eval]
  exact on

theorem goodModels (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (K : Type) [Field K] [NumberField K] {ζ A : ℝ} (hz : 0 < ζ)
    (small : ζ ≤ 3/22) (hA : 1 ≤ A) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ B : ℝ in atTop, ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      f.totalDegree = 3 → smoothTop g → ¬ruled (geometric (affineCubicClosure g 1 0)) →
      largeCoefficients g (B^A) → ∀ M : ℝ, 0 ≤ M →
      (∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red →
        (Fintype.card k).Prime → B^(9/22:ℝ) ≤ Fintype.card k → (Fintype.card k:ℝ) ≤ 2*B^(9/22:ℝ) →
        let h := map red f
        h.totalDegree = 3 → smoothTop h → Irreducible (geometric h) →
        CardBound (surfaceLines (geometric (affineCubicClosure h 1 0))) D →
        CardBound {a : Vec (𝓞 K) 3 | (eval a f = 0 ∧ ∀ i, integralWidth (a i:K) B) ∧
          retainedTangentAt (RingHom.ker red) f a (B^(3/22-ζ))} M) →
      CardBound (zeroBox g B) (C*B + 2*M) := by
  obtain ⟨D,d,hD,certificate⟩ := retainedCubic_certificate K
  let E := A*((d:ℝ)+1)
  have aE : A ≤ E := le_mul_of_one_le_right (zero_le_one.trans hA)
    (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  obtain ⟨C,hC,average⟩ := tangentCount curvesIn primes K hz small (hA.trans aE)
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [average,eventually_ge_atTop (2:ℝ)] with B avg hB
  intro f g deg smooth nr size M nonneg perGood
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have wide : 2 ≤ B^A := hB.trans (by simpa using Real.rpow_le_rpow_of_exponent_le one hA)
  obtain ⟨c,nc,norm,retain⟩ := certificate (B^A) wide f deg smooth nr size
  have dg : g.totalDegree = 3 := by simpa only [g,totalDegree,support_map_of_injective f RingOfIntegers.coe_injective] using deg
  have expand := Real.rpow_le_rpow_of_exponent_le one aE
  have bound : ((Ideal.span {c}).absNorm:ℝ) ≤ B^E := by
    rw [← Real.rpow_mul_natCast bp.le] at norm
    exact norm.trans (Real.rpow_le_rpow_of_exponent_le one (by dsimp [E]; nlinarith))
  apply avg f dg smooth (fun j hj ↦ ⟨(size j hj).1,fun v ↦ ((size j hj).2 v).trans expand⟩) c nc bound M nonneg
  intro I hi good
  have mem : I ∈ primeDyad K (B^(9/22:ℝ)) ∧ I.absNorm.Prime := by simpa [degreeOnePrimes] using hi
  let : I.IsMaximal := mem.1.2.1.isMaximal mem.1.1
  let k := 𝓞 K ⧸ I
  let := Ideal.Quotient.field I
  let := Ring.HasFiniteQuotients.finiteQuotient mem.1.1
  let := Fintype.ofFinite k
  let red := Ideal.Quotient.mk I
  have card : Fintype.card k = I.absNorm := by rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
  obtain ⟨dh,sh,ir,lines⟩ := retain k red (fun z ↦ good (Ideal.Quotient.eq_zero_iff_mem.mp z))
  have count := perGood k red Ideal.Quotient.mk_surjective (card ▸ mem.2)
    (card ▸ mem.1.2.2.1) (card ▸ mem.1.2.2.2) dh sh ir lines
  simpa only [show RingHom.ker red = I from Ideal.mk_ker,Set.mem_ofPred_eq] using count

end DimensionGrowth.SharpCut
