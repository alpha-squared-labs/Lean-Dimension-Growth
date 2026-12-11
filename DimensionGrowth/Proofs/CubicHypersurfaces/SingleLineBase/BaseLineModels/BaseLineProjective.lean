/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineReductionCertificate
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRegularRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineCentreSupports
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimTwoPrimeBox
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! The remaining finite-field input for `Claim.descendedSingularPlane` is the masked nonopposite
contribution on the large endpoint fibres of the base-line presentation.
The rational prime, all complementary rows, every original vertex and
the projective count are assembled here. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The sole local input left here is the contribution with two nonzero
endpoint outputs and geometric fibre dimension greater than three.
The shift and frequency, both masks and the full cubic are over the
actual residue field. -/
def BaseLineLargeEndpointRows : Prop :=
  ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k], max 3 p₀<ringChar k →
    ∀ (F : Poly k 10) (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6),
      F.IsHomogeneous 3 → M.base.Infinite → M.genericallyFinite → (∀ i,M.outputs i=geometric (H.outputs i)) →
      let e := splitEndpointCoordinates k 6 4
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∀ ψ : AddChar k ℂ,ψ≠1 → rows (fun s : Vec k (10+10) ↦ if front s=0 ∨
          baseLineSmallEndpoint M (Fin.append (e (front s)).2 (normalCovector e (back s))) then 0 else
        scalarPiece ψ F {x | H.mapValue (e x).2≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s))
        baseLineCentreTable b C

private theorem baseLine_maskedRows_of_large (top : Claim.topDegreeTwists) (large : BaseLineLargeEndpointRows) :
    ∃ (C : ℝ) (b p : ℕ),0<C ∧ 3≤p ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
      ∀ (F : Poly k 10) (H : NormalForms k 4 6) (M : NormalForms (Alg k) 4 6),
      F.IsHomogeneous 3 → M.base.Infinite → M.genericallyFinite → (∀ i,M.outputs i=geometric (H.outputs i)) →
      let e := splitEndpointCoordinates k 6 4
      (∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual) →
      ∃ Z : Set (Vec (Alg k) 10),complexity Z 21 ∧ codimAtLeast Z 2 ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
        rows (fun s : Vec k (10+10) ↦ if front s=0 then 0 else scalarPiece ψ F {x | ¬geomGrid Z x}
          (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s)) (baseLineRegularTable++baseLineCentreTable) b C := by
  obtain ⟨c,b,p,cp,regular⟩ := sixQuaternary_baseLine_regularRows twoEndpointGeometry top
  obtain ⟨d,a,r,dp,exception⟩ := large
  refine ⟨c+d,b+a,max p (max 3 r),add_pos_of_pos_of_nonneg cp dp,(le_max_left ..).trans (le_max_right ..),?_⟩
  intro k _ _ big F H M hom inf gen out e form
  obtain ⟨Z,cx,cod,mask,low⟩ := regular k ((le_max_left ..).trans_lt big) F e H M inf gen out form
  refine ⟨Z,cx,cod,fun ψ nt ↦ ?_⟩
  have high := exception k ((le_max_right ..).trans_lt big) F H M hom inf gen out form ψ nt
  rw [←mask] at high
  have all := rows_add cp.le dp (low ψ nt) high
  convert all using 1
  funext s
  by_cases zero : front s=0
  · simp [zero]
  by_cases small : baseLineSmallEndpoint M (Fin.append (e (front s)).2 (normalCovector e (back s)))
  · simp [e] at small
    simp [e,zero,small]
  · simp [e] at small
    simp [e,zero,small]

private def baseLineResidueFrame {k : Type} [Field k] {n : ℕ} (F : Poly k n) : Prop :=
  ∃ (A : Matrix (Fin (6+4)) (Fin n) k) (H : NormalForms k 4 6),Function.Surjective A.mulVecLin ∧
    F=normalFramePolynomial A H.outputs H.residual ∧ H.geometricModel.base.Infinite ∧ H.geometricModel.genericallyFinite

private theorem baseLine_groundModel {k : Type} [Field k] {n : ℕ} {F : Poly k n} (frame : baseLineResidueFrame F) :
    ∃ H : NormalForms k 4 6,H.hasModel F ∧ H.geometricModel.base.Infinite := by
  obtain ⟨A,H,onto,eq,inf,_⟩ := frame
  let E := splitEndpointCoordinates k 6 4
  refine ⟨H,⟨E.toLinearMap.comp A.mulVecLin,E.surjective.comp onto,fun x ↦ ?_⟩,inf⟩
  rw [eq,normalFramePolynomial_eval]
  rfl

private theorem baseLine_groundScale {k : Type} [Field k] {n : ℕ} {F : Poly k n} {c : k} (nz : c≠0)
    (family : ∃ H : NormalForms k 4 6,H.hasModel F ∧ H.geometricModel.base.Infinite) :
    ∃ H : NormalForms k 4 6,H.hasModel (c • F) ∧ H.geometricModel.base.Infinite := by
  obtain ⟨H,⟨L,onto,values⟩,inf⟩ := family
  let N : NormalForms k 4 6 := {H with residual:=c • H.residual,cubic:=(homogeneousSubmodule (Fin 4) k 3).smul_mem c H.cubic}
  let P := (c • (LinearMap.fst k (Vec k 6) (Vec k 4))).prod (LinearMap.snd k (Vec k 6) (Vec k 4))
  refine ⟨N,⟨P.comp L,?_,fun x ↦ ?_⟩,inf⟩
  · rintro ⟨a,t⟩
    obtain ⟨x,hx⟩ := onto (c⁻¹ • a,t)
    exact ⟨x,(congrArg P hx).trans (Prod.ext (smul_inv_smul₀ nz a) rfl)⟩
  · change eval x (c • F)=dot (c • (L x).1) (H.mapValue (L x).2)+eval (L x).2 (c • H.residual)
    simp only [smul_eq_C_mul,map_mul,eval_C,values,mul_add]
    rw [show dot (c • (L x).1) (H.mapValue (L x).2)=c*dot (L x).1 (H.mapValue (L x).2) from smul_dotProduct ..]

/-- The full sharp projective estimate for this family over an arbitrary fixed
number field follows from only the large-fibre masked rows, the top-degree
estimate and the three arithmetic inputs. -/
theorem sixQuaternary_infiniteBase_sharp_of_largeRows (top : Claim.topDegreeTwists) (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference)
    (large : BaseLineLargeEndpointRows) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ ∃ H : NormalForms K 4 6,H.hasModel F ∧ H.geometricModel.base.Infinite) := by
  by_cases enough : 10≤n
  swap
  · exact ⟨1,one_pos,fun F _ _ _ ⟨_,⟨_,onto,_⟩,_⟩ ↦
      (enough (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim⟩
  obtain ⟨C,b,p,cp,three,ordinary⟩ := baseLine_maskedRows_of_large top large
  obtain ⟨d,_,opp⟩ := sixQuaternary_baseLine_oppositeFixedRows
  obtain ⟨a,lift⟩ := scalarPiece_nonzeroQuotientRows 10 n b
  obtain ⟨v,liftOpp⟩ := scalarPiece_nonzeroQuotientRows 10 n d
  let T := baseLineRegularTable++baseLineCentreTable
  let R := oppositeRankTable 10 baseLineOppositeCost
  let A := quotientFrequencyTable (n-10) T
  let D := quotientFrequencyTable (n-10) R
  have test : ∀ i∈A++D,(1+(1:ℝ)/5)*i.1-(1/5)*i.2≤(n:ℝ)-3-1/5 := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · apply quotientFrequency_fifthExponent enough T _ i h
      intro s hs
      have val := (List.mem_append.mp hs).elim (baseLineRegularTable_fifth s) (baseLineCentreTable_fifth s)
      exact val.trans_eq (by norm_num)
    · exact quotientFrequency_fifthExponent enough R (fun i h ↦ (baseLineOpposite_fifth i h).trans_eq (by norm_num)) i h
  obtain ⟨c,positive,B₀,box⟩ := scaledMaskedTable_goodPrimeBox budget diff K n (n+21) (a+v) (by omega)
    (C+2) (A++D) (1/5) (by norm_num) (by norm_num) test
  apply sharp_of_scaledIntegralBoxes K n _ (fun _ nz model ↦ baseLine_groundScale nz model)
  intro h growth
  have arithmetic := cubicIntegralBox_of_residueEstimate good K n p (fun _ _ F ↦ baseLineResidueFrame F)
    (4/5) (6/5) (by norm_num) (by norm_num)
  obtain ⟨B,cert⟩ := sixQuaternary_infiniteBase_reductionCertificate K n
  have counts := arithmetic ⟨B,fun F limit big hom width geo frame ↦ by
    obtain ⟨H,model,inf⟩ := baseLine_groundModel frame
    obtain ⟨w,nz,sz,keep⟩ := cert F limit big hom width H model inf
    exact ⟨w,nz,sz,fun l _ ρ unit ↦ ⟨(keep l ρ unit).1 geo,(keep l ρ unit).2⟩⟩⟩
  suffices inner : ∃ C₀ > (0:ℝ), ∃ B₁ : ℝ,∀ B≥B₁,∀ F : Poly (𝓞 K) n, F.IsHomogeneous 3 →
      (∀ d,integralWidth (F.coeff d:K) (B^h)) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → baseLineResidueFrame g → CardBound (zeroBox g B) (C₀*B^((n:ℝ)-2)) by
    obtain ⟨c,cp,m,count⟩ := inner
    refine ⟨c,cp,m,?_⟩
    rintro height big F hom width g geo ⟨H,model,inf⟩
    obtain ⟨_,_,A,N,_,onto,eq,pos,gen⟩ := sixQuaternary_infiniteBase_normalizedFrame H model inf
    exact count height big F hom width geo ⟨A,N,onto,eq,pos,gen⟩
  apply counts ⟨c,positive,B₀,?_⟩ h growth
  intro B high P Q small big apart
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  let _ := Ring.HasFiniteQuotients.finiteQuotient big.1
  let fieldSize := Fintype.ofFinite (𝓞 K ⧸ Q)
  let _ := fieldSize
  intro F hom nz char G geo ⟨Q',H,sur,form,inf,gen⟩
  let k := 𝓞 K ⧸ Q
  have hc : 3<ringChar k := three.trans_lt char
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun z ↦ hc.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using z)))⟩
  obtain ⟨rank,g,L,onto,eq,hg,M,base,principal,out,geom,phase⟩ :=
    sixQuaternary_rationalQuotient geo.1 Q' H H.geometricModel sur form (fun _ ↦ rfl) gen
  have pos : M.base.Infinite := base ▸ inf
  obtain ⟨Z,cx,cod,usable⟩ := ordinary k char g H M hg pos principal out phase
  let U := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let bad := U ⁻¹' Z
  let S := {x : Vec k 10 | ¬geomGrid Z x}
  have mask : {y : Vec k n | ¬geomGrid bad y}=L ⁻¹' S := by
    ext x
    change (¬U (extendVec (algebraMap k (Alg k)) x)∈Z) ↔ ¬extendVec (algebraMap k (Alg k)) (L x)∈Z
    rw [geometricQuotient_extendVec]
  apply box B high P Q (by simpa only [show 1-(1:ℝ)/5=4/5 by norm_num] using small)
    (by simpa only [show 1+(1:ℝ)/5=6/5 by norm_num] using big) apart F hom nz
    (by change 2≤(1/5:ℝ)*(effective G:ℝ);rw [rank];norm_num) bad (complexity_linearPullback U cx)
    (codimAtLeast_surjectivePreimage U (geometricQuotient_surjective L onto) cod)
  intro instance' ψ nt
  have same : instance'=fieldSize := Subsingleton.elim ..
  subst instance'
  let J (s : Vec k (n+n)) := if front s∈vertex G then 0 else
    scalarPiece ψ G {x | ¬geomGrid bad x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front s) (back s)
  let O (s : Vec k (n+n)) := if front s∈vertex G then 0 else
    scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front s) (back s)
  have vtx := surjectiveQuotient_vertex_of_effective L onto g eq rank
  have first : rows J A a C := by
    dsimp only [J]
    rw [mask,vtx,eq]
    simpa only [SetLike.mem_coe,LinearMap.mem_ker] using
      lift k L onto ψ nt g S (fun _ _ a r ↦ a*r*(a+r)≠0) C T cp.le (usable ψ nt)
  have second : rows O D v 2 := by
    dsimp only [O]
    rw [vtx,eq]
    simpa only [SetLike.mem_coe,LinearMap.mem_ker,Set.preimage_univ] using
      liftOpp k L onto ψ nt g Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 R (by norm_num)
        (opp k g ψ hg ⟨M,geom,pos⟩ nt (by omega))
  refine ⟨fun x ↦ J x+O x,rows_add cp.le (by norm_num) first second,?_⟩
  intro u away l
  change u∉vertex G at away
  simp only [J,O,show front (Fin.append u l)=u from funext (Fin.append_left u l),
    show back (Fin.append u l)=l from funext (Fin.append_right u l),away,ite_false]
  exact le_rfl

/-- Every branch of `Claim.descendedSingularPlane` is accounted for once the exceptional high-fibre
estimate is supplied in the ten effective variables. -/
theorem descendedSingularPlane_of_largeEndpointRows (finite : Claim.finiteBaseSixOutputs)
    (ternary : Claim.sixIndependentTernaryQuadrics) (top : Claim.topDegreeTwists) (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference)
    (large : BaseLineLargeEndpointRows) : Claim.descendedSingularPlane :=
  descendedSingularPlane_of_baseLine finite ternary top good budget diff
    (sixQuaternary_infiniteBase_sharp_of_largeRows top good budget diff large)

end DimensionGrowth
