/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateSplitFlag
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagTwoOutputRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularNonopposite
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum

/-! Original-coordinate fourth moments and both-endpoint nonopposite
rows on all even extensions of a residue field with a conjugate span. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def nineOriginalRegularPair {k : Type} [Field k] [Fintype k] (F : Poly k 9)
    (H : Submodule k (Vec k 9)) (ψ : AddChar k ℂ) (h w : Vec k 9) (σ ρ : k) : ℂ :=
  (Fintype.card k:ℂ)⁻¹^2 * phaseSum ψ {x | x∉H ∧ x+h∉H ∧ x+ρ • h∉H}
    (fun x ↦ ((1-ρ)*σ)*eval x F+(ρ*σ)*eval (x+h) F+dot w x)

theorem nineRankSixGround_regularMoment {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {D U H : Submodule k (Vec k 9)}
    (flag : normalFlag F D U H 6) (dim : finrank k U=6)
    (small : finrank k (U ⊓ sectionVertexSpace F H : Submodule k (Vec k 9))≤4)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h : Vec k 9) (σ ρ : k) (ns : σ≠0) :
    ∑ w : Vec k 9,‖nineOriginalRegularPair F H ψ h w σ ρ‖^4≤19*residueSize k^19 := by
  obtain ⟨L,G,M,Q,c,eq,gh,sym,det,qh,rank,binary,_,model,hyper⟩ :=
    nineRankSixGround_binaryFrame hom flag dim small
  obtain ⟨P,ph,bsize,form⟩ := NineRegular.binaryPhaseOfTernaryBlock M Q qh rank binary c model
  have odd : ringChar k≠2 := fun e ↦ NeZero.ne (2:k) (@CharP.cast_eq_zero k _ 2 (ringChar.of_eq e))
  have fourth := nineRegularScalarPair_fourthMoment ψ nt odd gh M sym det P c form ph bsize (L h) σ ρ ns
  let T := rankTwoDualFrame L
  have changePair (w : Vec k 9) : nineOriginalRegularPair F H ψ h w σ ρ=nineRegularScalarPair ψ G (L h) (T w) σ ρ := by
    unfold nineOriginalRegularPair nineRegularScalarPair phaseSum
    apply congrArg ((Fintype.card k:ℂ)⁻¹^2 * ·)
    conv_rhs => rw [←L.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have v (a : Vec k 9) : eval a F=eval (L a) G := by rw [eq,eval_linearPullback];rfl
    have mask (a : Vec k 9) := (hyper a).not
    simp only [Set.mem_ofPred_eq,LinearEquiv.coe_toEquiv,←L.map_add,←L.map_smul]
    simp only [mask,v,T,rankTwoDualFrame_pair]
  calc
    _ = ∑ w : Vec k 9, ‖nineRegularScalarPair ψ G (L h) (T w) σ ρ‖^4 := by simp_rw [changePair]
    _ = ∑ w : Vec k 9, ‖nineRegularScalarPair ψ G (L h) w σ ρ‖^4 :=
      T.toEquiv.sum_comp (fun w ↦ ‖nineRegularScalarPair ψ G (L h) w σ ρ‖^4)
    _ ≤ _ := fourth

theorem nineConjugateSharedRootFlag_extensionRows (moment : Claim.twoOutputMoment) (projection : Claim.projectScalarStrata) :
    ∃ (C b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)] (F : Poly k 9),
    F.IsHomogeneous 3 → ∀ (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
    normalFlag (geometric F) A S (baseSpace H) 6 → finrank (Alg k) S+3=9 → nineConjugateSharedRootFlag F H S →
    ∀ (E : IntermediateField k (Alg k)) [FiniteDimensional k E] [Fintype E] [NeZero (2:E)] [NeZero (3:E)],
      p₀<ringChar E → Even (finrank k E) →
      let P := map (algebraMap k E) F
      let J := planeFieldExtension E H
      ∀ (ψ : AddChar E ℂ),ψ≠1 →
        (∀ h σ ρ, σ≠0 → ∑ w : Vec E 9,‖nineOriginalRegularPair P J ψ h w σ ρ‖^4≤19*residueSize E^19) ∧
        fitsFifth (n:=9) (fun z ↦ scalarPiece ψ P {x | x∉J} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨C,b,p,rows⟩ := nineRankSixGround_nonopposite moment projection
  refine ⟨C,b,p,?_⟩
  intro k _ _ _ F hom H A S flag width res E _ _ _ _ char even P J ψ nt
  obtain ⟨⟨D,ground⟩,dim,small⟩ := nineConjugateSharedRootFlag_splitFlag hom flag width res E even
  exact ⟨nineRankSixGround_regularMoment (hom.map _) ground dim small ψ nt,
    rows E char P (hom.map _) D (planeFieldPoints E S) J ground dim small ψ nt⟩

end DimensionGrowth
