/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineLargeFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineMaskedCentre

/-! The exceptional fibres are evaluated over the residue field in a
frame for the descended base line. This completes the six-quaternary
branch of `Claim.descendedSingularPlane` at arbitrary original vertex dimension. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The fixed exceptional table applies to the entire original masked
term after setting it to zero outside the large endpoint fibres. -/
theorem sixQuaternary_baseLine_largeRows : BaseLineLargeEndpointRows := by
  obtain ⟨b,estimate⟩ := baseLineCentreCorrelation_fixedRows
  refine ⟨4,b+21,0,by norm_num,?_⟩
  intro k _ _ char F H M _ inf _ defn E phase ψ nt
  have card : 2<Fintype.card k :=
    (show 2<ringChar k from by omega).trans_le (Nat.le_of_dvd Fintype.card_pos (ringChar.dvd (FiniteField.cast_card_eq_zero k)))
  obtain ⟨T,A,one,output,large⟩ := sixQuaternary_largeEndpoint_groundFrame (Finset.univ : Finset k) (by simpa using card) H M defn inf
  let e := E.trans ((LinearEquiv.refl k (Vec k 6)).prodCongr T.symm)
  let G := linearPullback T.toLinearMap H.residual
  have hom : G.IsHomogeneous 3 := homogeneous_linearPullback _ H.cubic
  have eq (a x) : eval (e.symm (a,x)) F=dot a (A (baseLineQuadraticValue x))+eval x G := by
    change eval (E.symm (a,T x)) F=_
    rw [phase,output,show eval x G=eval (T x) H.residual from eval_linearPullback ..]
  have mask : {y : Vec k 10 | H.mapValue (E y).2≠0}={y | A (baseLineQuadraticValue (e y).2)≠0} := by
    ext y
    change H.mapValue (E y).2≠0 ↔ A (baseLineQuadraticValue (T.symm (E y).2))≠0
    rw [←output,T.apply_symm_apply]
  let small (s : Vec k (10+10)) := baseLineSmallEndpoint M (Fin.append (E (front s)).2 (normalCovector E (back s)))
  have parameters (s : Vec k (10+10)) (active : ¬small s) :
      ((e (front s)).2 0≠0 ∨ (e (front s)).2 1≠0) ∧ A (baseLineQuadraticValue (e (front s)).2)=0 ∧
        normalCovector e (back s)=0 := by
    obtain ⟨off,root,van⟩ := large (E (front s)).2 (normalCovector E (back s)) active
    refine ⟨off,root,?_⟩
    funext i
    change dot (back s) (E.symm (Pi.single i 1,T 0))=0
    rw [map_zero]
    exact congrFun van i
  by_cases present : ∃ s,¬small s
  · obtain ⟨z,hz⟩ := present
    obtain ⟨off,root,_⟩ := parameters z hz
    obtain ⟨U,cs,pointwise⟩ := estimate k card ψ nt F e A G one hom eq (e (front z)).2 off root
    refine ⟨U,fun a ha ↦ ⟨(cs a ha).1.enlarge (by omega),(cs a ha).2⟩,fun s ↦ ?_⟩
    obtain ⟨a,ha,mem,cap⟩ := pointwise s
    refine ⟨a,ha,mem,?_⟩
    by_cases discarded : front s=0 ∨ small s
    · dsimp only [small] at discarded
      simp only [discarded,ite_true,norm_zero]
      exact (norm_nonneg _).trans cap
    have ⟨off,root,van⟩ := parameters s (fun h ↦ discarded (Or.inr h))
    dsimp only [small] at discarded
    simp only [discarded,ite_false,mask,baseLine_extraPoint_maskedCorrelation F e A one G eq ψ nt (front s) (back s) off root van]
    exact cap
  let all : Chart (Alg k) 20 := ⟨[],[]⟩
  refine ⟨fun a ↦ if a=(0,0) then Set.univ else ∅,?_,fun s ↦ ?_⟩
  · intro a _
    by_cases z : a=(0,0)
    · subst a
      simp only [ite_true]
      exact ⟨⟨by omega,[all],by simp,by simp [all,Chart.bounded],by simp [all,Chart.carrier]⟩,
        Or.inr ⟨by decide,by simp [affineDim_univ]⟩⟩
    · simp only [z,ite_false]
      exact ⟨⟨by omega,[],by simp,by simp,by simp⟩,Or.inl rfl⟩
  · have skip : front s=0 ∨ small s := Or.inr (Classical.byContradiction fun h ↦ present ⟨s,h⟩)
    refine ⟨(0,0),(finiteSupportTable_mem baseLineCentreRow _).mpr ⟨0,rfl⟩,by simp,?_⟩
    dsimp only [small] at skip
    simp only [skip,ite_true,norm_zero]
    norm_num

/-- The point bound for a descended singular plane over every fixed number field and in every
original dimension. -/
theorem descendedSingularPlane_proved (finite : Claim.finiteBaseSixOutputs) (ternary : Claim.sixIndependentTernaryQuadrics)
    (top : Claim.topDegreeTwists) (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (diff : Claim.twoPrimeDifference) : Claim.descendedSingularPlane :=
  descendedSingularPlane_of_largeEndpointRows finite ternary top good budget diff sixQuaternary_baseLine_largeRows

end DimensionGrowth
