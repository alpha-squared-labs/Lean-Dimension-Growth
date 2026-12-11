/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightUniqueSixSpace
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSpecializationFrame
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import Mathlib.Tactic

/-! The unique contained codimension-two space in the original moving cubic,
including all original vertex variables. Its normal quotient is defined over
the base field, including a finite residue field of odd characteristic. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.MovingEightPair
open MovingEightSpecialization (Frame)
variable {k : Type} [Field k] {n : ℕ}

private theorem normal_surj : Function.Surjective (normalProjection k) := by
  intro t; refine ⟨![0,0,0,t 0,t 1,0,0,0],?_⟩; funext i; fin_cases i <;> rfl

private theorem model_axis (U : Frame k n) (hq : ∀ i,(U.forms i).IsHomogeneous 2) (hc : U.tail.IsHomogeneous 3)
    (a : Vec k 3) (y : Vec k 5) : eval (Fin.append a y) U.equation=
      dot a (output U.b (U.forms 2) y)+remainder (U.pencil hq hc) y := by
  rw [U.equation_eval hq hc]
  have shape : Fin.append a y=![a 0,a 1,a 2,y 0,y 1,y 2,y 3,y 4] := by
    funext i; cases i using Fin.addCases (m:=3) (n:=5) with
    | left i => rw [Fin.append_left]; fin_cases i <;> rfl
    | right i => rw [Fin.append_right]; fin_cases i <;> rfl
  rw [shape]
  simp [MovingEightSpecialization.coords,output,remainder,normal,dot,Fin.sum_univ_two,Fin.sum_univ_three]
  ring

private theorem axis_vanish (U : Frame k n) (hq : ∀ i,(U.forms i).IsHomogeneous 2) (hc : U.tail.IsHomogeneous 3)
    (z : Vec k 8) (inside : z∈(normalProjection k).ker) : eval z U.equation=0 := by
  have zero : (![z 3,z 4] : Vec k 2)=0 := by funext i; fin_cases i <;> first | exact congrFun inside 0 | exact congrFun inside 1
  have vanish {d : ℕ} {Q : Poly k 2} (hom : Q.IsHomogeneous d) (pos : d≠0) : eval (0 : Vec k 2) Q=0 := by simpa [pos] using hom.eval_smul (0:k) (0 : Vec k 2)
  rw [U.equation_eval hq hc]
  have zz : (![0,0] : Vec k 2)=0 := by funext i; fin_cases i <;> rfl
  have qzero (i) : constantCoeff (U.forms i)=0 := by simpa using vanish (hq i) (by decide)
  have czero : constantCoeff U.tail=0 := by simpa using vanish hc (by decide)
  simp [MovingEightSpecialization.coords,zz,show z 3=0 from congrFun zero 0,show z 4=0 from congrFun zero 1,
    MovingEightSpecialization.Frame.b,MovingEightSpecialization.Frame.pencil,Pencil.matrix,quad,dot,
    qzero,czero]

private theorem minRank_of_nonzero (P : Pencil k 2) (all : ∀ t,t≠0 → P.matrix t≠0) : P.minRank 1 := by
  intro t nt
  by_contra! rank
  have z : (P.matrix t).rank=0 := by omega
  let A := P.matrix t
  have dims : finrank k A.mulVecLin.range=0 := (finrank_range_mulVecLin A).trans z
  have lin : A.mulVecLin=0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp dims)
  have eq : A=0 := Matrix.mulVecLin_injective (by simpa using lin)
  exact all t nt eq

/-- In arbitrary original coordinates the moving cubic contains a unique
space of codimension two and has no larger contained space. -/
theorem uniqueContainedSpace [Infinite k] [NeZero (2:k)] (F : Poly k n) (moving : movingEight F) :
    ∃ S : Submodule k (Vec k n),finrank k S+2=n ∧ (∀ x∈S,eval x F=0) ∧
      ∀ W : Submodule k (Vec k n),n≤finrank k W+2 → (∀ x∈W,eval x F=0) → W=S := by
  obtain ⟨U,⟨hq,hc,base,sur,reg,all⟩,rfl⟩ := (MovingEightSpecialization.moving_iff _).mp moving
  let L := U.A.mulVecLin
  let N := normalProjection k
  let S := N.ker.comap L
  have dl := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from sur),finrank_top,finrank_fin_fun,finrank_fin_fun] at dl
  change 8+finrank k L.ker=n at dl
  have dn := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr normal_surj,finrank_top,finrank_fin_fun,finrank_fin_fun] at dn
  change 2+finrank k N.ker=8 at dn
  have ds := quotientComap_finrank L sur N.ker
  have size : finrank k S+2=n := by change finrank k N.ker+finrank k L.ker=finrank k S at ds; omega
  refine ⟨S,size,fun x hx ↦ (U.original_eval x).trans (axis_vanish U hq hc _ hx),?_⟩
  intro W large van
  let V := W.map L
  have lower : finrank k W≤finrank k (V.comap L) := Submodule.finrank_mono (Submodule.le_comap_map _ _)
  have dim := quotientComap_finrank L sur V
  have room : finrank k W≤finrank k V+finrank k L.ker := lower.trans_eq dim.symm
  have limit : 8+finrank k L.ker≤(finrank k V+2)+finrank k L.ker := calc
    _ = n := dl
    _ ≤ finrank k W+2 := large
    _ ≤ (finrank k V+finrank k L.ker)+2 := Nat.add_le_add_right room _
    _ = _ := by ac_rfl
  have dimV : 6≤finrank k V := by have cap := Nat.le_of_add_le_add_right limit; omega
  have eq := sixSpace_unique U.equation (U.pencil hq hc) U.b (U.forms 2) reg (minRank_of_nonzero _ all)
    (fun i ↦ hq _) (hq 2) base (model_axis U hq hc) V dimV (by rintro _ ⟨x,hx,rfl⟩; exact (U.original_eval x).symm.trans (van x hx))
  apply Submodule.eq_of_le_of_finrank_le _ (by omega : finrank k S≤finrank k W)
  exact (show W≤V.comap L from Submodule.le_comap_map _ _).trans (le_of_eq (congrArg (Submodule.comap L) eq))

/-- The descended space and its two-dimensional quotient use the ground field.
All geometric contained spaces of the required dimension are identified with
its scalar extension. -/
theorem groundContainedSpace [IsGalois k (Alg k)] [NeZero (2:k)] (F : Poly k n) (moving : movingEight (geometric F)) :
    ∃ (S : Submodule k (Vec k n)) (N : Vec k n →ₗ[k] Vec k 2), Function.Surjective N ∧ N.ker=S ∧
      finrank k S+2=n ∧ (∀ x∈baseSpace S,eval x (geometric F)=0) ∧
      ∀ W : Submodule (Alg k) (Vec (Alg k) n),n≤finrank (Alg k) W+2 → (∀ x∈W,eval x (geometric F)=0) → W=baseSpace S := by
  let ι := algebraMap k (Alg k)
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  obtain ⟨T,dim,van,unique⟩ := uniqueContainedSpace (geometric F) moving
  have desc : baseSpace (planeFieldPoints k T)=T := by
    apply baseSpace_of_galoisStable; intro σ
    apply congrArg SetLike.coe (unique (geometricPlaneAction n σ T) (by rw [geometricPlaneAction_finrank]; omega) ?_)
    rintro _ ⟨x,hx,rfl⟩
    change eval (extendVec σ.toRingHom x) (geometric F)=0
    rw [geometricAut_eval,van x hx,map_zero]
  let S := planeFieldPoints k T
  have sz : finrank k S+2=n := by rw [←baseSpace_finrank,show baseSpace S=T from desc]; exact dim
  have dq := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dq
  let b := finBasisOfFinrankEq k (Vec k n ⧸ S) (show finrank k (Vec k n ⧸ S)=2 by omega)
  let N := b.equivFun.toLinearMap.comp S.mkQ
  have ker : N.ker=S := by
    ext x; change b.equivFun (S.mkQ x)=0 ↔ x∈S
    rw [b.equivFun.map_eq_zero_iff]; exact Submodule.Quotient.mk_eq_zero S
  refine ⟨S,N,b.equivFun.surjective.comp S.mkQ_surjective,ker,sz,?_,?_⟩
  · exact desc ▸ van
  · intro W high on; exact (unique W high on).trans desc.symm

end DimensionGrowth.MovingEightPair
