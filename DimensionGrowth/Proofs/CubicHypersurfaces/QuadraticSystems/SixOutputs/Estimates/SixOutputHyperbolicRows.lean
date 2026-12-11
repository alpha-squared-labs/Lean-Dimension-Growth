/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputHyperbolicFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureAxisRows

/-! The high hyperbolic trace row is transported in its original twenty
parameters with the same open at both endpoints. -/
@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.SixOutputConjugate
open SixOutputHyperbolic SixOutputMixedFrame
variable {k : Type} [Field k]

private def physicalOrder : Fin 20 ≃ Fin 20 where
  toFun := ![11,12,13,14,15,16,17,0,1,2,6,7,8,9,10,18,19,3,4,5]
  invFun := ![7,8,9,17,18,19,10,11,12,13,14,0,1,2,3,4,5,6,15,16]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem covectors (v : Vec k 5) (w : Vec k 2) (l : Vec k 3) :
    normalCovector (splitEndpointCoordinates k 5 5) (physical v w l)=v ∧
    tangentCovector (splitEndpointCoordinates k 5 5) (physical v w l)=Fin.append w l := by
  have read (a b : Vec k 5) :
      dot (physical v w l) (Fin.append a b)=v ⬝ᵥ a+Fin.append w l ⬝ᵥ b := by
    unfold physical dot dotProduct
    rw [Fin.sum_univ_add (a:=5) (b:=5)]
    simp only [Fin.append_left,Fin.append_right]
  constructor
  · funext i
    change dot (physical v w l) (Fin.append (Pi.single i 1) (0 : Vec k 5))=v i
    rw [read,dotProduct_single_one,dotProduct_zero,add_zero]
  · funext i
    change dot (physical v w l) (Fin.append (0 : Vec k 5) (Pi.single i 1))=Fin.append w l i
    rw [read,dotProduct_zero,zero_add,dotProduct_single_one]

private theorem physical_trace [Fintype k] [NeZero (2:k)] (M : SixPolarBinaryModel k) (c : k)
    (output : ∀ x,M.ternary.mapValue x=ternarySquareCentreMap x) (factor : ∀ x,M.factor x=x 0)
    (mixed : ∀ i,M.mixed i=0) (res : ∀ x,eval x M.ternary.residual=c*(x 2)^3)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) :
    scalarPiece ψ (cubic c) {y | values (six y).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0)
      (physical d h p) (physical v w l)=trace (splitModel M) ψ p l v d h w := by
  let E := splitEndpointCoordinates k 5 5
  let N := splitModel M
  have phase (a b x) : eval (E.symm (a,Fin.append b x)) (cubic c)=dot a (N.ternary.mapValue x)+N.tailValue b x := by
    have van : N.linearTerm x=0 := funext fun i ↦ by
      change eval x (M.mixed i)=0
      rw [mixed,map_zero]
    rw [show E.symm (a,Fin.append b x)=physical a b x from rfl,five_value,SixPolarBinaryModel.tailValue,van,
      show dot (0 : Vec k 2) b=0 from zero_dotProduct _,add_zero]
    change _=dot a (M.ternary.mapValue x)+(M.factor x*quad (hyperbolic k) b+eval x M.ternary.residual)
    rw [output,factor,res,add_assoc]
  have mask : {y | values (six y).2≠0}={y | N.ternary.mapValue (back (m:=2) (E y).2)≠0} := by
    ext y
    change (values (six y).2≠0) ↔ M.ternary.mapValue (back (m:=2) (E y).2)≠0
    rw [output];exact not_congr (common_mask y).symm
  obtain ⟨nv,tv⟩ := covectors v w l
  have eq := N.scalarPiece_split (cubic c) E phase ψ nt (physical d h p) (physical v w l)
  dsimp only at eq
  rw [show normalCovector E (physical v w l)=v from nv,show tangentCovector E (physical v w l)=Fin.append w l from tv,
    show (E (physical d h p)).1=d from funext (Fin.append_left _ _),
    show (E (physical d h p)).2=Fin.append h p from funext (Fin.append_right _ _),
    show front (Fin.append h p)=h from funext (Fin.append_left _ _),show back (Fin.append h p)=p from funext (Fin.append_right _ _),
    show front (Fin.append w l)=w from funext (Fin.append_left _ _),show back (Fin.append w l)=l from funext (Fin.append_right _ _)] at eq
  exact mask.symm ▸ eq

private theorem low_or_high (a : ℝ × ℕ)
    (member : a∈([(5,0),(6,2),(0,0),(6,3),(13/2,5),(7,8)] ++
      finiteSupportTable (RationalPlaneZeroCentre.splitCentreRow 6))) : a.1≤13/2 ∨ a=(7,8) := by
  rcases List.mem_append.mp member with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp h
  fin_cases i <;> norm_num [RationalPlaneZeroCentre.splitCentreRow]

/-- Off a single codimension-eight algebraic support, the complete
hyperbolic trace on its actual displacement and frequency variables is
bounded by C q⁶√q. Both endpoint masks agree with the six-output masks. -/
theorem hyperbolic_high_row :
    ∃ (B : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k]
      (M : SixPolarBinaryModel k) (c : k), (∀ x,M.ternary.mapValue x=ternarySquareCentreMap x) →
      (∀ x,M.factor x=x 0) → (∀ i,M.mixed i=0) → (∀ x,eval x M.ternary.residual=c*(x 2)^3) →
      3<ringChar k → ∀ ψ : AddChar k ℂ,ψ≠1 →
      ∃ S : Set (Vec (Alg k) 20),complexity S B ∧ codimAtLeast S 8 ∧ ∀ p l v d h w,
        ¬geomGrid S (pack p l v d h w) →
        ‖trace (splitModel M) ψ p l v d h w‖≤C*residueSize k^6*Real.sqrt (residueSize k) := by
  obtain ⟨C,B,pos,rows⟩ := SixOutputCube.split_cube_rows
  refine ⟨20+B,C,pos,?_⟩
  intro k _ _ M c output factor mixed res high ψ nt
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun h ↦ high.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using h)))⟩
  have size : 3<Fintype.card k :=
    high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨S,cx,bound⟩ := rows k (cubic c) (cubic_hom c) six c (six_value c) size ψ nt (by omega) (by omega)
  have top := cx (7,8) (List.mem_append_left _ (by simp))
  let φ := algebraMap k (Alg k)
  let R := LinearMap.funLeft (Alg k) (Alg k) physicalOrder
  have sur : Function.Surjective R := fun z ↦ ⟨fun i ↦ z (physicalOrder.symm i),
    funext fun i ↦ congrArg z (physicalOrder.symm_apply_apply i)⟩
  refine ⟨R ⁻¹' S (7,8),complexity_linearPullback R top.1,codimAtLeast_surjectivePreimage R sur top.2,?_⟩
  intro p l v d h w off
  let z := Fin.append (physical d h p) (physical v w l)
  have perm : R (extendVec φ (pack p l v d h w))=extendVec φ z := by funext i;fin_cases i <;> rfl
  obtain ⟨a,ha,mem,cap⟩ := bound z
  have low := (low_or_high a ha).resolve_right (fun eq ↦ off (show R (extendVec φ (pack p l v d h w))∈S (7,8)
    from perm ▸ eq ▸ mem))
  change ‖scalarPiece ψ (cubic c) {y | values (six y).2≠0} (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)‖≤_ at cap
  rw [show front z=physical d h p from funext (Fin.append_left _ _),
    show back z=physical v w l from funext (Fin.append_right _ _),physical_trace M c output factor mixed res ψ nt] at cap
  let q := residueSize k
  have one : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have pow : q^(13/2:ℝ)=q^6*Real.sqrt q := by
    rw [show (13/2:ℝ)=6+(1/2:ℝ) by norm_num,Real.rpow_add (by linarith : 0<q),←Real.sqrt_eq_rpow]
    norm_num
  exact cap.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one low) pos.le).trans_eq
    (show C*q^(13/2:ℝ)=C*q^6*Real.sqrt q by rw [pow,mul_assoc]))

end DimensionGrowth.SixOutputConjugate
