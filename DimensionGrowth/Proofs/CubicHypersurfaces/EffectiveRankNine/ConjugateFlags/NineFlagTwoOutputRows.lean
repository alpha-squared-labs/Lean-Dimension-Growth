/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagOutputRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveHessianExclusions
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularNonopposite
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryBinaryShift
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! Nonopposite rows of the quadric-span count in effective rank nine for full transverse rank and two or
three independent binary outputs on a descended span. The original
hyperplane selects both endpoints before and after completing the square. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def nineDescendedTwoOutputFlag {k : Type} [Field k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ) : Prop :=
  R=6 ∧ ∃ U : Submodule k (Vec k 9),baseSpace U=S ∧
    finrank k (U ⊓ sectionVertexSpace F H : Submodule k (Vec k 9))≤4

theorem nineRankSixGround_binaryFrame {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {D U H : Submodule k (Vec k 9)}
    (ground : normalFlag F D U H 6) (wu : finrank k U=6)
    (small : finrank k (U ⊓ sectionVertexSpace F H : Submodule k (Vec k 9))≤4) :
    ∃ (L : Vec k 9 ≃ₗ[k] Vec k 9) (G : Poly k 9) (M : Mat k 6) (Q : Fin 6 → Poly k 3) (c : Poly k 3),
      F=linearPullback L.toLinearMap G ∧ G.IsHomogeneous 3 ∧ M.IsSymm ∧ M.det≠0 ∧
      (∀ i,(Q i).IsHomogeneous 2) ∧ 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction Q))) ∧
      (∀ i (t : Vec k 3),eval t (Q i)=eval ![0,t 1,t 2] (Q i)) ∧ c.IsHomogeneous 3 ∧
      (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M Q (fun z ↦ eval z c) x t) ∧
      ∀ x,x∈H ↔ back (m:=6) (n:=3) (L x) 0=0 := by
  obtain ⟨E,M,B,C,sym,rank,bh,_,span,hyper,model,output⟩ :=
    normalFlag_quadricBlockFrame (N:=6) hom ground wu
  have nr := flagBlock_binaryRank_add_vertex hom ground E B bh span hyper output
  have small' : finrank k (U ⊓ sectionVertexSpace F H : Submodule k (Vec k (6+3)))≤4 := small
  have two : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) := by omega
  have det : M.det≠0 := ((mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr
    (rank.trans (Fintype.card_fin 6).symm))).map detMonoidHom).ne_zero
  have form (v : Vec k 9) : eval v F=quadricZeroCentreModel M B (fun z ↦ eval z C) (E v).1 (E v).2 := by
    simpa only [Prod.mk.eta,LinearEquiv.symm_apply_apply] using model (E v).1 (E v).2
  obtain ⟨Q,c,T,qh,ch,restr,binary,sur,preserve,std⟩ :=
    NineRegular.binaryFrameOfTernary hom M B C sym det bh E.toLinearMap E.surjective form
  let e := splitEndpointCoordinates k 6 3
  let L := e.symm.toLinearMap.comp T
  have onto : Function.Surjective L := e.symm.surjective.comp sur
  have bij : Function.Bijective L := ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto,onto⟩
  let J := (LinearEquiv.ofBijective L bij).symm
  let G := linearPullback J.toLinearMap F
  have inv (v : Vec k 9) : L (J v)=v := (LinearEquiv.ofBijective L bij).apply_symm_apply _
  have fr (v : Vec k 9) : T (J v)=e v := (e.apply_symm_apply _).symm.trans (congrArg e (inv v))
  have normal (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=
      quadricZeroCentreModel M Q (fun z ↦ eval z c) x t := by
    rw [show G=_ from rfl,eval_linearPullback,std,show T (J.toLinearMap (Fin.append x t))=(x,t) from (fr _).trans (Prod.ext (funext fun i ↦ Fin.append_left ..) (funext fun i ↦ Fin.append_right ..))]
  have eq : F=linearPullback L G := frame_inverse_pullback (LinearEquiv.ofBijective L bij) F
  refine ⟨LinearEquiv.ofBijective L bij,G,M,Q,c,eq,homogeneous_linearPullback J.toLinearMap hom,
    sym,det,qh,restr.symm ▸ two,binary,ch,normal,?_⟩
  intro x
  change x∈H ↔ (Fin.append (T x).1 (T x).2) ((0:Fin 3).natAdd 6)=0
  rw [Fin.append_right,preserve,hyper]
  rfl

theorem nineRankSixGround_nonopposite (moment : Claim.twoOutputMoment) (projection : Claim.projectScalarStrata) :
    ∃ (A b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (F : Poly k 9),F.IsHomogeneous 3 →
      ∀ (D U H : Submodule k (Vec k 9)),normalFlag F D U H 6 → finrank k U=6 →
      finrank k (U ⊓ sectionVertexSpace F H : Submodule k (Vec k 9))≤4 →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F {x | x∉H}
        (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) A b := by
  classical
  obtain ⟨A,b,p,rows⟩ := NineRegular.nonopposite_rows moment projection
  obtain ⟨j,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨A,j,p,?_⟩
  intro k _ _ _ _ char F hom D₀ U H ground wu small
  obtain ⟨L,G,M,Q,c,eq,gh,sym,det,qh,two,binary,ch,normal,hyper⟩ := nineRankSixGround_binaryFrame hom ground wu small
  intro ψ nt
  let Q₀ := {v : Vec k 9 | back (m:=6) (n:=3) v 0≠0}
  let keep := fun (_ _ : Vec k 9) (a r : k) ↦ a*r*(a+r)≠0
  have bound := rows k char G gh M sym det Q qh two
    binary c ch normal ψ nt
  have raised := lift k L.toLinearMap L.surjective ψ nt G Q₀ ∅ keep A (Nat.cast_nonneg _) (by simpa [keep,Q₀] using bound)
  have hit : {x : Vec k 9 | x∉H}=L.toLinearMap ⁻¹' Q₀ := by
    ext v
    exact (hyper v).not
  rw [hit]
  apply raised.of_norm_le
  intro z
  rw [←eq]
  simp [keep]

theorem nineDescendedTwoOutputFlag_rows (moment : Claim.twoOutputMoment) (projection : Claim.projectScalarStrata) :
    ∃ (A b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀<ringChar k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H : Submodule k (Vec k 9)) (D S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),
      normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=9 →
      nineDescendedTwoOutputFlag F H S R →
      let O := {v : Vec (Alg k) 9 | v∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) A b := by
  classical
  obtain ⟨A,b,p,table⟩ := nineRankSixGround_nonopposite moment projection
  refine ⟨A,max 13 b,p,?_⟩
  intro k _ _ _ _ _ char F hom eff H D S R flag width covered O
  obtain ⟨rfl,U,rfl,small⟩ := covered
  obtain ⟨D₀,ground⟩ := normalFlag_ground_of_span hom flag
  have wu : finrank k U=6 := by rw [baseSpace_finrank] at width;omega
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag width none
  have mask : quadricMarkedEndpointOpen (geometric F) D (baseSpace U) (baseSpace H) 6 none=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (6:ℕ)≠4) bad |>.elim⟩⟩
  rw [mask] at adm
  obtain ⟨cx,V,m,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,m,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nt
  have bound := (table k char F hom D₀ U H ground wu small ψ nt).enlarge (le_max_right 13 b)
  have mask : {x : Vec k 9 | geomGrid O x}={x | x∉H} := by
    ext x
    change (x∉planeFieldPoints k (baseSpace H)) ↔ x∉H
    rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H]
  rw [mask]
  apply bound.of_norm_le
  intro z
  split_ifs
  · exact norm_zero.trans_le (norm_nonneg _)
  · exact le_rfl

end DimensionGrowth
