/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixLevelFive
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixLevelSix
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantTraceDual
import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetGeometricFrame
import all DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetLevelSixRow

/-! The four exceptional supports in the original nine displacement and
nine frequency coordinates. In the Hermitian case the geometric shifts
and dual coordinates are recovered by the same rational trace pairing. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem determinantMatrix_traceCoordinates {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] [NeZero (2:E)] (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (model : matrixPresentation F U 0) (degree : finrank k E=1 ∨ finrank k E=2) :
    ∃ (φ : E →ₐ[k] Alg k) (J : Vec (Alg k) (9+9) →ₗ[Alg k] Vec (Alg k) (9+9)),
      ∀ (z : Vec k (9+9)) (A : Mat E 3), (∀ x, algebraMap k E (dot (back z) x)=(A*U x).trace) →
        J (determinantJointPoint ((U (front z)).map φ) (A.map φ))=extendVec (algebraMap k (Alg k)) z := by
  classical
  let φ : E →ₐ[k] Alg k := IsAlgClosed.lift
  let f := φ.toRingHom
  let ι := algebraMap k (Alg k)
  let e (i : Fin 9) : Vec k 9 := Pi.single i 1
  choose D _ read using fun i : Fin 9 ↦ matrixPresentation_dualTrace F U model degree (e i)
  let primal : Mat (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 9 := {
    toFun := fun H i ↦ ((D i).map f*H).trace
    map_add' := by intro M N; funext i; simp [mul_add]
    map_smul' := by intro c H; funext i; simp }
  let dual : Mat (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 9 := {
    toFun := fun A i ↦ (A*(U (e i)).map f).trace
    map_add' := by intro M N; funext i; simp [add_mul]
    map_smul' := by intro c A; funext i; simp }
  have paired (M N : Mat E 3) : (M.map f*N.map f).trace=f (M*N).trace := by
    have prod : (M*N).map f=M.map f*N.map f := Matrix.ext fun i j ↦ f.map_matrix_mul M N i j
    rw [←prod,AddMonoidHom.map_trace]
  have base (x : Vec k 9) : primal ((U x).map f)=extendVec ι x := by
    funext i
    change ((D i).map f*(U x).map f).trace=ι (x i)
    rw [paired,←read,show f (algebraMap k E (dot (e i) x))=ι (dot (e i) x) from φ.commutes _]
    exact congrArg ι (show e i ⬝ᵥ x=x i by simp [e])
  have frequency (l : Vec k 9) (A : Mat E 3) (trace : ∀ x, algebraMap k E (dot l x)=(A*U x).trace) :
      dual (A.map f)=extendVec ι l := by
    funext i
    change (A.map f*(U (e i)).map f).trace=ι (l i)
    rw [paired,←trace,show f (algebraMap k E (dot l (e i)))=ι (dot l (e i)) from φ.commutes _]
    exact congrArg ι (show l ⬝ᵥ e i=l i by simp [e])
  let J := (splitEndpointCoordinates (Alg k) 9 9).symm.toLinearMap.comp
    ((primal.comp (determinantJointShift (Alg k))).prod (dual.comp (determinantJointFrequency (Alg k))))
  refine ⟨φ,J,fun z A trace ↦ ?_⟩
  let B := determinantJointPoint ((U (front z)).map f) (A.map f)
  change Fin.append (primal (determinantJointShift (Alg k) B)) (dual (determinantJointFrequency (Alg k) B))=_
  rw [show determinantJointShift (Alg k) B=(U (front z)).map f from determinantJointShift_point ..,
    show determinantJointFrequency (Alg k) B=A.map f from determinantJointFrequency_point ..,base,frequency _ _ trace]
  exact @Fin.append_castAdd_natAdd 9 9 (Alg k) (extendVec ι z)

private theorem levelFiveMap {E L : Type} [Field E] [Field L] (f : E →+* L) (H A : Mat E 3)
    (level : detExceptional 5 H A) : detExceptional 5 (H.map f) (A.map f) := by
  have product (X Y : Mat E 3) : (X*Y).map f=X.map f*Y.map f := Matrix.ext fun i j ↦ f.map_matrix_mul X Y i j
  have kill (X Y : Mat E 3) (zero : X*Y=0) : X.map f*Y.map f=0 := by rw [←product,zero]; ext; exact map_zero f
  have test (s : Bool) (pass : determinantRankTwoTest s H A) : determinantRankTwoTest s (H.map f) (A.map f) := by
    apply (determinantRankTwoTest_iff ..).mpr
    intro i
    exact (determinantRankTwoEquation_map f H A s i).symm.trans
      ((congrArg f ((determinantRankTwoTest_iff ..).mp pass i)).trans f.map_zero)
  rcases level with low|⟨inv,bad⟩|⟨two,scalar|nil⟩|⟨one,left|right⟩
  · exact Or.inl ((determinantFrame_rankMap f A).le.trans low)
  · refine Or.inr (Or.inl ⟨(f.map_det H).symm ▸ (map_ne_zero_iff f f.injective).mpr inv,?_⟩)
    exact product A H ▸ determinantNoncyclic_map f (A*H) bad
  · exact Or.inr (Or.inr (Or.inl ⟨(determinantFrame_rankMap f H).trans two,Or.inl (test true scalar)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨(determinantFrame_rankMap f H).trans two,Or.inr (test false nil)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(determinantFrame_rankMap f H).trans one,Or.inl (kill A H left)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(determinantFrame_rankMap f H).trans one,Or.inr (kill H A right)⟩))

theorem determinantMatrix_originalSupports :
    ∃ b, ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
      [NeZero (2:E)] [NeZero (3:E)] (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3),
      matrixPresentation F U 0 → (finrank k E=1 ∨ finrank k E=2) →
      ∃ P Q S T : Set (Vec (Alg k) (9+9)),
        complexity P b ∧ codimAtLeast P 1 ∧ complexity Q b ∧ codimAtLeast Q 3 ∧
        complexity S b ∧ codimAtLeast S 7 ∧ complexity T b ∧ codimAtLeast T 13 ∧
        ∀ (z : Vec k (9+9)) (A : Mat E 3), front z≠(0 : Vec k 9) →
          (∀ x, algebraMap k E (dot (back z) x)=(A*U x).trace) →
          let w := extendVec (algebraMap k (Alg k)) z
          let H := U (front z)
          (detExceptional 4 H A → w∈P) ∧ (detExceptional 5 H A → w∈Q) ∧
          (detExceptional 6 H A → w∈S) ∧ (detExceptional 7 H A → w∈T) := by
  obtain ⟨b₄,four⟩ := determinantMatrix_levelFourGeometry
  obtain ⟨b₅,five⟩ := determinantMatrix_levelFiveGeometry
  obtain ⟨b₆,six⟩ := determinantMatrix_levelSixGeometry
  obtain ⟨b₇,seven⟩ := determinantMatrix_levelSevenGeometry
  obtain ⟨b,img⟩ := determinantFrame_linearImage 18 18 (b₄+b₅+b₆+b₇)
  refine ⟨b,?_⟩
  intro k E _ _ _ _ _ _ _ F U model degree
  obtain ⟨φ,J,pair⟩ := determinantMatrix_traceCoordinates F U model degree
  let f := φ.toRingHom
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat,map_zero] using φ.injective.ne (NeZero.ne (3:E))⟩
  obtain ⟨P,cP,dP,p₄⟩ := four (Alg k)
  obtain ⟨Q,cQ,dQ,p₅⟩ := five (Alg k)
  obtain ⟨S,cS,dS,p₆⟩ := six (Alg k)
  obtain ⟨T,cT,dT,p₇⟩ := seven (Alg k)
  have a := img (Alg k) P J (cP.enlarge (by omega))
  have b := img (Alg k) Q J (cQ.enlarge (by omega))
  have c := img (Alg k) S J (cS.enlarge (by omega))
  have d := img (Alg k) T J (cT.enlarge (by omega))
  refine ⟨J '' P,J '' Q,J '' S,J '' T,a.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (a.2 17 dP)⟩,
    b.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (b.2 15 dQ)⟩,
    c.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (c.2 11 dS)⟩,
    d.1,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d.2 5 dT)⟩,?_⟩
  intro z A nonzero trace
  let H := U (front z)
  let w := determinantJointPoint (H.map f) (A.map f)
  have hit (B : Set (Vec (Alg k) (9+9))) (mem : w∈B) : extendVec (algebraMap k (Alg k)) z∈J '' B :=
    ⟨w,mem,pair z A trace⟩
  have nz : H.map f≠0 := by
    intro zero
    apply nonzero
    apply model.1
    rw [map_zero]
    ext i j
    exact f.injective ((congrFun (congrFun zero i) j).trans f.map_zero.symm)
  refine ⟨fun level ↦ hit P (p₄ _ _ ?_),fun level ↦ hit Q (p₅ _ _ (levelFiveMap f H A level)),
    fun level ↦ hit S (p₆ _ _ nz (levelSix_fieldMap f H A level)),fun level ↦ hit T (p₇ _ _ ?_)⟩
  · exact (determinantLevelFourMask_map f H A).symm.trans ((congrArg f (determinantLevelFourMask_of_exceptional H A level)).trans f.map_zero)
  · obtain ⟨one,zero⟩ := level
    exact ⟨(determinantFrame_rankMap f H).trans one,by rw [zero]; ext; exact f.map_zero⟩

end DimensionGrowth
