/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularVaryingScalars
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPhysicalWeights
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization

/-! Full-dimensional scalar-pair fibres of the sixth compact rank and its
weight-six part project into a fixed set in the original eighteen coordinates. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Field of definition of a geometric parameter gives a finite Frobenius
spectrum whose filtered multiplicity is bounded by its total cardinality. -/
theorem geometricWeightRank_le_rank {k : Type} [Field k] [Fintype k] {m n b : ℕ}
    (Z : Phase k m n) (desc : Z.definedOver) (size : Z.bounded b)
    (odd : ringChar k≠2) (ψ : AddChar k ℂ) (nt : ψ≠1) (z : Vec (Alg k) m) (i : ℕ) (j : ℤ) :
    referenceEtale.weightRank Z ψ z i j ≤ referenceEtale.rank Z ψ z i := by
  let L := Deligne.parameterResidueField z
  have tr := (Deligne.referenceEtale_traceAndWeights k m n Z ψ odd desc ⟨b,size⟩ nt L L.val
    (Deligne.residueParameter z)).1 i
  exact ((tr.2.2.1 j).le.trans (Multiset.card_le_card (Multiset.filter_le _ _))).trans tr.1.le

/-- The original displacement, covector and scalar pair transported to the
parameters of the common ternary phase. -/
def pairParameter {K : Type} [Field K] (F : Poly K (6+3)) (h w : Vec K (6+3)) (s : Vec K 2) :
    Vec K (3+(6+3)) :=
  Fin.append ![s 0,s 1,back (m:=6) h 0] (shiftedFrequency (scalarScale s • gradientAt F h) w)

/-- The largest geometric scalar strata that can carry a nonvanishing
sixth compact rank or a nonzero weight-six summand of that rank. -/
def sixthRankPairFibre {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ) (M : Mat k 6)
    (B : Fin 6 → Poly k 2) (c : Poly k 3) (F : Poly (Alg k) (6+3)) (h w : Vec (Alg k) (6+3)) :
    Set (Vec (Alg k) 2) :=
  {s | scalarScale s≠0 ∧ referenceEtale.rank (scalarFamily M⁻¹ B c) ψ (pairParameter F h w s) 6≠0}

def weightSixPairFibre {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ) (M : Mat k 6)
    (B : Fin 6 → Poly k 2) (c : Poly k 3) (F : Poly (Alg k) (6+3)) (h w : Vec (Alg k) (6+3)) :
    Set (Vec (Alg k) 2) :=
  {s | scalarScale s≠0 ∧ referenceEtale.weightRank (scalarFamily M⁻¹ B c) ψ (pairParameter F h w s) 6 6≠0}

theorem weightSixPairFibre_subset {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (M : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (hb : ∀ i,(B i).IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (F : Poly (Alg k) (6+3)) (h w : Vec (Alg k) (6+3)) :
    weightSixPairFibre ψ M B c F h w ⊆ sixthRankPairFibre ψ M B c F h w := by
  rintro s ⟨ns,hit⟩
  have le := geometricWeightRank_le_rank (scalarFamily M⁻¹ B c) (scalarFamily_definedOver _ _ _)
    (scalarFamily_bounded _ _ _ hb hc) odd ψ nt (pairParameter F h w s) 6 6
  exact ⟨ns,fun z ↦ hit (Nat.eq_zero_of_le_zero (le.trans z.le))⟩

theorem sixthRankPairFibre_subset : ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (M : Mat k 6), M.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    ∀ (F : Poly (Alg k) (6+3)) (h w : Vec (Alg k) (6+3)),
    sixthRankPairFibre ψ M B c F h w ⊆
      constantPairFibre F (M.map (algebraMap k (Alg k))) (fun i ↦ geometric (B i)) (geometric c) h w := by
  obtain ⟨p₀,van⟩ := scalarFamily_sixthRank_constant
  refine ⟨p₀,?_⟩
  intro k _ _ large ψ nt M det B c hb hc F h w s hs
  let η := algebraMap k (Alg k)
  let U := scalarScale s
  let p := back (m:=6) h 0
  let W := shiftedFrequency (U • gradientAt F h) w
  have inv : (M⁻¹).map η=(M.map η)⁻¹ := by
    apply Eq.symm (Matrix.inv_eq_right_inv ?_)
    rw [←Matrix.map_mul,Matrix.mul_nonsing_inv _ det.isUnit,Matrix.map_one _ η.map_zero η.map_one]
  have left : front (n:=3) W = (2:Alg k)⁻¹ • front (n:=3) w+U • ((2:Alg k)⁻¹ • front (n:=3) (gradientAt F h)) := by
    funext i
    change Fin.append _ _ (i.castAdd 3)=_
    rw [Fin.append_left]
    change (2:Alg k)⁻¹*(w (i.castAdd 3)+U*(gradientAt F h (i.castAdd 3)))=_
    change _=(2:Alg k)⁻¹*w (i.castAdd 3)+U*((2:Alg k)⁻¹*gradientAt F h (i.castAdd 3))
    ring
  have right : back (m:=6) W = back (m:=6) w+U • back (m:=6) (gradientAt F h) :=
    funext fun i ↦ Fin.append_right _ _ i
  obtain ⟨a,flat⟩ := van k large M⁻¹ B c hb hc ψ (pairParameter F h w s) nt hs.2
  refine ⟨hs.1,a,?_⟩
  intro t keep
  have ns : s 0≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul hs.1)
  have vals := scalarValues M⁻¹ B c (s 0) (s 1) p W t ns
  have eq := (vals.2 keep).symm.trans (flat t (vals.1.mpr keep))
  change s 0*eval₂Hom η t c+dot (back (m:=6) W) t-quad ((M⁻¹).map η)
      (fun i ↦ s 0*eval₂Hom η ![t 1,t 2] (B i)+front (n:=3) W i)/(s 0*t 0)=a at eq
  rw [left,right,inv] at eq
  simpa only [U,η,geometric,MvPolynomial.eval_map,MvPolynomial.coe_eval₂Hom] using eq

/-- With binary output rank at least two, all full-dimensional geometric
scalar-pair fibres of degree six (including weight six) project into the
same complexity-31, codimension-seven original displacement-frequency set. -/
theorem fullSixthPairProjection : ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)]
    [NeZero (3:Alg k)], p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 →
    ∀ (M : Mat k 6), M.IsSymm → M.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    let η := algebraMap k (Alg k)
    let G := fun i ↦ geometric (B i)
    let D := denseScalarSupport (M.map η) G
    2≤finrank (Alg k) (Submodule.span (Alg k) (Set.range G)) →
    ∀ (F : Poly (Alg k) (6+3)),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=t 0*quad (M.map η) x+2*dot (fun i ↦ eval ![t 1,t 2] (G i)) x+eval t (geometric c)) →
    complexity D 31 ∧ codimAtLeast D 7 ∧ ∀ (h w : Vec (Alg k) (6+3)) (S : Set (Vec (Alg k) 2)),
      affineDim S=2 → (S⊆sixthRankPairFibre ψ M B c F h w ∨ S⊆weightSixPairFibre ψ M B c F h w) →
      Fin.append h w∈D := by
  obtain ⟨p₀,rankSub⟩ := sixthRankPairFibre_subset
  refine ⟨max 2 p₀,?_⟩
  intro k _ _ _ _ large ψ nt M sym det B c hb hc η G D rank F cubic model
  have det' : (M.map η).det≠0 := by
    rw [show (M.map η).det=η M.det from (η.map_det M).symm]
    exact (map_ne_zero η).mpr det
  have geo := denseScalarSupport_geometry (M.map η) (sym.map η) det' G rank
  refine ⟨geo.1,geo.2,?_⟩
  intro h w S full inside
  have toRank := inside.elim id (fun sub ↦ sub.trans (weightSixPairFibre_subset ψ nt
    (ne_of_gt ((le_max_left ..).trans_lt large)) M B c hb hc F h w))
  exact fullConstantPairFibre_mem cubic (M.map η) (sym.map η) G (fun i ↦ (hb i).map η)
    (geometric c) (hc.map η) model h w S full (toRank.trans
      (rankSub k ((le_max_right ..).trans_lt large) ψ nt M det B c hb hc F h w))

end DimensionGrowth.NineRegular
