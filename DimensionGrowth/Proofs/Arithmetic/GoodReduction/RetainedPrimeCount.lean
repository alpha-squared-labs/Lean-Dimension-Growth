/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.ShortTangentPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Transfer a per-prime estimate back to the original cubic surface.
The half-pool belongs to each point separately. Repeated original lines
in the polar cuts and all genuine short tangents are already accounted for. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Filter
open scoped Classical
namespace DimensionGrowth

/-- The two residue conditions imposed on the actual gradient at a point. -/
def retainedTangentAt {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K))
    (f : Poly (𝓞 K) 3) (a : Vec (𝓞 K) 3) (Y : ℝ) : Prop :=
  (∃ j, eval a (pderiv j f) ∉ I) ∧
    ∀ y : Vec (𝓞 K) 3, (∀ i, integralWidth (y i:K) Y) → jetLinear f a y ∈ I → y = 0

/-- A uniform count M for each retained prime costs at most 2M in the
original integral box, in addition to the short-tangent contribution.
The geometric certificate c is common to the surface. -/
theorem CurveCountingInput.retainedTangent_surfaceCount (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (K : Type) [Field K] [NumberField K] {η ζ A : ℝ} (hη : 0 < η) (hz : 0 < ζ)
    (small : ζ ≤ 3/22) (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∀ᶠ B : ℝ in atTop, ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      g.totalDegree = 3 → smoothTop g → largeCoefficients g (B^A) →
      ∀ c : 𝓞 K, c ≠ 0 → ((Ideal.span {c}).absNorm:ℝ) ≤ B^A →
      let Z := {a : Vec (𝓞 K) 3 | eval a f = 0 ∧ ∀ i, integralWidth (a i:K) B}
      ∀ M : ℝ, 0 ≤ M →
      (∀ I ∈ degreeOnePrimes K (B^(9/22:ℝ)), c ∉ I →
        CardBound {a ∈ Z | retainedTangentAt I f a (B^(3/22-ζ))} M) →
      CardBound (zeroBox g B) (C*B^(1+η) + 2*M) := by
  obtain ⟨C,hC,polar⟩ := curvesIn.trueShortTangent_scale K hη hz.le small
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),retainedTangent_manyPrimes primes K hz small hA] with B big pool
  intro f g degree smooth coeff c nc size Z M hM perPrime
  let Q := degreeOnePrimes K (B^(9/22:ℝ))
  let Y := B^(3/22-ζ)
  let T := trueShortTangentPoints f B Y
  have short : CardBound T (C*B^(1+η)) := polar B big f degree smooth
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
  have image : CardBound (vec '' Z) (C*B^(1+η)+2*M) :=
    ⟨total.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le total.1)).trans total.2⟩
  apply image.subset
  rintro x ⟨wx,on⟩
  let a : Vec (𝓞 K) 3 := fun i ↦ ⟨x i,wx.1 i⟩
  refine ⟨a,⟨?_,fun i ↦ ⟨(a i).property,wx.2 i⟩⟩,rfl⟩
  apply RingOfIntegers.coe_injective (K := K)
  change (algebraMap (𝓞 K) K) (eval a f) = 0
  rw [MvPolynomial.map_eval]
  exact on

abbrev retainedTangent_surfaceCount (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).retainedTangent_surfaceCount

end DimensionGrowth
