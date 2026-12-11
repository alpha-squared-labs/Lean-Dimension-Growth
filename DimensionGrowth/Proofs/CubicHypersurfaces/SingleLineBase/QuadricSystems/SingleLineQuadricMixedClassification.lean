/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricMixedFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoHessianRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricRulingFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoStandardFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars

/-! Classification of the four independent outputs on a single-line quadric
image. The argument applies over the field carrying the initial binary square. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k] {n : ℕ}

private theorem binaryMixed_factors (m : Vec k 2 →ₗ[k] Dual k (Vec k 2)) (nz : m≠0)
    (sing : ¬Function.Bijective m) :
    ∃ f g : Dual k (Vec k 2),f≠0 ∧ g≠0 ∧ ∀ x z,m x z=f x*g z := by
  have dim : finrank k (Vec k 2)=finrank k (Dual k (Vec k 2)) := by simp
  have low : m.range≠⊤ := fun h ↦
    let s := LinearMap.range_eq_top.mp h
    sing ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr s,s⟩
  have pos : m.range≠⊥ := fun h ↦ nz (LinearMap.range_eq_bot.mp h)
  have lo := Submodule.one_le_finrank_iff.mpr pos
  have hi := Submodule.finrank_lt low
  rw [←dim,finrank_fin_fun] at hi
  have one : finrank k m.range=1 := by omega
  obtain ⟨g,mem,ng⟩ := Submodule.exists_mem_ne_zero_of_ne_bot pos
  let u : m.range := ⟨g,mem⟩
  have nu : u≠0 := fun h ↦ ng (congrArg Subtype.val h)
  obtain ⟨w,unit⟩ := (LinearMap.surjective_iff_ne_zero.mpr ng) 1
  let f := (LinearMap.applyₗ w).comp m
  have form (x z) : m x z=f x*g z := by
    obtain ⟨s,hs⟩ := (finrank_eq_one_iff_of_ne_zero' u nu).mp one ⟨m x,⟨x,rfl⟩⟩
    have sr : s • g=m x := congrArg Subtype.val hs
    have fs : f x=s := by change m x w=s;rw [←sr,LinearMap.smul_apply,unit,smul_eq_mul,mul_one]
    rw [fs,←sr,LinearMap.smul_apply,smul_eq_mul]
  refine ⟨f,g,fun z ↦ nz ?_,ng,form⟩
  apply LinearMap.ext;intro x;apply LinearMap.ext;intro y
  rw [form,z];simp

private def binarySwap : Vec k 2 ≃ₗ[k] Vec k 2 where
  toFun x := ![x 1,x 0]
  invFun x := ![x 1,x 0]
  left_inv x := by funext i;fin_cases i <;> rfl
  right_inv x := by funext i;fin_cases i <;> rfl
  map_add' x y := by funext i;fin_cases i <;> rfl
  map_smul' c x := by funext i;fin_cases i <;> rfl

private theorem MixedFrame.rankOneFrame {M : NormalForms k 4 4} (D : MixedFrame M)
    (sing : ¬Function.Bijective D.mixed) :
    ∃ J O : Vec k 4 ≃ₗ[k] Vec k 4,∀ t,O (M.mapValue t)=SingleLineRankOneQuadric.output (J t) := by
  obtain ⟨f,g,nf,ng,prod⟩ := binaryMixed_factors D.mixed D.nonzero sing
  obtain ⟨U,fu⟩ := SquareProjection.coordinates (finrank_fin_fun (R:=k) (n:=2)) f nf
  obtain ⟨V,gv⟩ := SquareProjection.coordinates (finrank_fin_fun (R:=k) (n:=2)) g ng
  let X := U.symm.trans binarySwap
  let J := ((D.source.trans (X.prodCongr V.symm)).trans (splitEndpointCoordinates k 2 2).symm)
  let p : Fin 3 → Poly k 2 := ![MvPolynomial.X 0^2,MvPolynomial.X 1^2,MvPolynomial.X 1*MvPolynomial.X 0]
  let q (i : Fin 3) := linearPullback X.toLinearMap (p i)
  have hom (i) : (q i).IsHomogeneous 2 := by
    apply homogeneous_linearPullback
    fin_cases i <;> first | exact isHomogeneous_X_pow _ _ | exact (isHomogeneous_X ..).mul (isHomogeneous_X ..)
  let pr := (LinearMap.fst k (Vec k 3) (Vec k 1)).comp (splitEndpointCoordinates k 3 1).toLinearMap
  let W := (binaryMomentRows q).mulVecLin.comp pr
  let T := LinearMap.pi (![(LinearMap.proj (0:Fin 3)).comp W,(LinearMap.proj (1:Fin 3)).comp W,
    (LinearMap.proj (2:Fin 3)).comp W,LinearMap.proj (3:Fin 4)] : Fin 4 → Dual k (Vec k 4))
  have read (t : Vec k 4) : T (D.output (M.mapValue t))=SingleLineRankOneQuadric.output (J t) := by
    let x := (D.source t).1
    let z := (D.source t).2
    have val (i : Fin 3) : W (D.output (M.mapValue t)) i=eval (X x) (p i) := by
      rw [D.formula];exact (binaryMomentRows_eval q hom x i).symm.trans (eval_linearPullback X.toLinearMap x _)
    have a : (J t) 0=X x 0 := rfl
    have b : (J t) 1=X x 1 := rfl
    have c : (J t) 2=V.symm z 0 := rfl
    have fx : f x=X x 1 := (congrArg f (U.apply_symm_apply x)).symm.trans (fu (U.symm x))
    have gz : g z=V.symm z 0 := (congrArg g (V.apply_symm_apply z)).symm.trans (gv (V.symm z))
    funext i
    fin_cases i
    · exact (val 0).trans (by simp [p,SingleLineRankOneQuadric.output,a])
    · exact (val 1).trans (by simp [p,SingleLineRankOneQuadric.output,b])
    · exact (val 2).trans (by simp [p,SingleLineRankOneQuadric.output,a,b])
    · change D.output (M.mapValue t) 3=(J t) 1*(J t) 2
      rw [D.formula,b,c];exact (prod x z).trans (by rw [fx,gz])
  let N := SingleLineRankOneQuadric.normal (0 : Poly k 4) (isHomogeneous_zero ..)
  have onto : Function.Surjective T := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [←normalQuadrics_spanValues N]
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,rfl⟩ := J.surjective t
    exact ⟨D.output (M.mapValue u),(read u).trans (SingleLineRankOneQuadric.normal_value _ _ _).symm⟩
  let E := LinearEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto,onto⟩
  exact ⟨J,D.output.trans E,read⟩

/-- Every single-line binary-square presentation has one of the two counted
mixed forms. The original presentation map may have a kernel of any dimension. -/
theorem squarePresentation_mixedCases [Infinite k] [NeZero (2:k)] {F : Poly k n} {M : NormalForms k 4 4}
    (model : M.hasModel F) (line : singleLine M.base) (square : M.hasBinarySquareOutputs) :
    SingleLineRankOneQuadric.presentation F ∨ rankTwoPresentation F := by
  obtain ⟨B⟩ := squareProjection_exists M line square
  obtain ⟨D⟩ := B.mixedFrame
  by_cases full : Function.Bijective D.mixed
  · refine Or.inr ⟨M,model,⟨D.source,D.output,LinearEquiv.ofBijective D.mixed full,0,rfl,fun t ↦ ?_⟩⟩
    simpa using D.formula t
  obtain ⟨J,O,values⟩ := D.rankOneFrame full
  obtain ⟨L,onto,form⟩ := model
  let G := linearPullback J.symm.toLinearMap M.residual
  let U := cotranspose O.symm
  let R := U.prodCongr J
  refine Or.inl ⟨G,homogeneous_linearPullback J.symm.toLinearMap M.cubic,
    R.toLinearMap.comp L,R.surjective.comp onto,fun t ↦ ?_⟩
  let z := (L t).2
  let v := (L t).1
  change eval t F=dot (U v) (fun i ↦ eval (J z) (SingleLineRankOneQuadric.forms k i))+eval (J z) G
  rw [funext (SingleLineRankOneQuadric.eval_forms (J z)),←values,cotranspose_dot,O.symm_apply_apply,
    eval_linearPullback,show J.symm.toLinearMap (J z)=z from J.symm_apply_apply _]
  exact form t

end DimensionGrowth.SingleLineOrdinaryRuling
