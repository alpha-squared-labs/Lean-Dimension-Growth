/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRayBaseChange
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightRaySupports
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports
import Mathlib.Tactic

/-! Fifth-scale rows for the actual nonzero centre on the first normal
axis. A rank-two member uses both phase equations even when the scalar
compatibility condition vanishes identically. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.MovingEightRaySupports
open MovingEightSingularDirection MovingEightFreeRay MovingEightPair
variable {k : Type} [Field k] [Fintype k]

private def rayRow : Fin 3 → ℝ × ℕ := ![(4,0),(9/2,3),(5,6)]

private theorem threeRows (S T : Set (Vec (Alg k) 16)) (G : Vec k 16 → ℂ)
    (sC : complexity S 499) (tC : complexity T 499) (sD : codimAtLeast S 3) (tD : codimAtLeast T 6)
    (bounds : ∀ z, ‖G z‖ ≤19*residueSize k^(5:ℝ) ∧ (¬geomGrid T z → ‖G z‖ ≤19*residueSize k^(9/2:ℝ)) ∧
      (¬geomGrid S z → ¬geomGrid T z → ‖G z‖ ≤19*residueSize k^(4:ℝ))) : fitsFifth (n:=8) G 19 1564 := by
  let supports : Fin 3 → Set (Vec (Alg k) 16) := ![Set.univ,S,T]
  apply fitsFifth_of_finiteSupports (n:=8) (b:=499) rayRow supports G 19
  · intro i; fin_cases i <;> norm_num [rayRow]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · let whole : Chart (Alg k) 16 := ⟨[],[]⟩
      exact ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [supports,whole,Chart.carrier]⟩
    · exact sC
    · exact tC
  · intro i; fin_cases i
    · exact Or.inr ⟨by decide,by simp [supports,rayRow,affineDim_univ]⟩
    · exact sD
    · exact tD
  · intro z
    obtain ⟨high,mid,small⟩ := bounds z
    by_cases deep : geomGrid T z
    · exact ⟨2,deep,high⟩
    by_cases exc : geomGrid S z
    · exact ⟨1,exc,mid deep⟩
    exact ⟨0,Set.mem_univ _,small exc deep⟩

omit [Fintype k] in
private theorem rank_one {P : Pencil k 2} (positive : 1≤P.M₀.rank) (row : ∀ j,P.M₀ 1 j=0) : P.M₀.rank=1 := by
  have col : P.M₀ 0 1=0 := (P.sym₀.apply 1 0).trans (row 0)
  have diag : P.M₀=diagonal ![P.M₀ 0 0,0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagonal,row,col]
  have small : P.M₀.rank≤1 := by
    rw [diag,rank_diagonal,Fintype.card_subtype]
    apply Finset.card_le_one.mpr
    intro i mi j mj
    fin_cases i <;> fin_cases j <;> first | rfl | solve | simp at mi | simp at mj
  omega

/-- A uniform fifth-scale budget for the first ray with a regular binary
pencil. At a singular member the last binary variable spans its radical. -/
theorem adapted_fitsFifth [NeZero (2:k)] [NeZero (3:k)] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (P : Pencil k 2) (reg : P.regular) (positive : 1≤P.M₀.rank) (axes : P.M₀.det=0 → ∀ j,P.M₀ 1 j=0)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2) (nz : H≠0)
    (model : ∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    fitsFifth (n:=8) (fun z ↦ raySlicedSum ψ F P b H (front (n:=8) z) (back (m:=8) z)) 19 1564 := by
  let ι := algebraMap k (Alg k)
  let Q := extendPencil ι P
  let B i := MvPolynomial.map ι (b i)
  let V := MvPolynomial.map ι H
  have hB (i) : (B i).IsHomogeneous 2 := (hb i).map ι
  have hV : V.IsHomogeneous 2 := hH.map ι
  have nV : V≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nz
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let G (z : Vec k 16) := raySlicedSum ψ F P b H (front (n:=8) z) (back (m:=8) z)
  change fitsFifth (n:=8) G 19 1564
  let q := residueSize k
  have qone : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have grow {a b : ℝ} (ab : a≤b) : q^a≤q^b := Real.rpow_le_rpow_of_exponent_le qone ab
  have price {x a b c : ℝ} (bound : x ≤ c*q^a) (h : c≤19) (hp : a≤b) : x≤19*q^b :=
    bound.trans (mul_le_mul h (grow hp) (Real.rpow_nonneg (by positivity) _) (by norm_num))
  have ec : complexity (∅ : Set (Vec (Alg k) 16)) 499 := ⟨by decide,[],by simp,by simp,by simp⟩
  have jc (r) := (joint_complexity r Q B V hB hV).enlarge (by decide : 24≤499)
  have pack (z : Vec k 16) : Fin.append (front (m:=8) (n:=8) z) (back (m:=8) (n:=8) z)=z := @Fin.append_castAdd_natAdd 8 8 k z
  by_cases singular : P.M₀.det=0
  · have row := axes singular
    have qr (j) : Q.M₀ 1 j=0 := by change ι (P.M₀ 1 j)=0; rw [row,map_zero]
    have rank := rank_one positive row
    by_cases free : ray true P b H=0
    · apply threeRows ∅ (MovingEightFreeRay.joint true Q B V) G ec (jc _) (Or.inl rfl)
        (joint_rankOne_codim Q B V (regular_extend ι P reg) qr (hB 1) hV nV)
      intro z
      obtain ⟨all,off⟩ := rankOne_rows hom P rank row b H hb hH model ψ nt odd free (front (n:=8) z) (back (m:=8) z)
      rw [pack] at off
      change ‖G z‖ ≤ 17*q^5 at all
      have gain (no : ¬geomGrid (MovingEightFreeRay.joint true Q B V) z) : ‖G z‖≤17*q^(4:ℝ) := by
        rw [Real.rpow_ofNat]; exact off (fun inside ↦ no (joint_extend ι true P b H z inside))
      rw [←Real.rpow_ofNat] at all
      exact ⟨price all (by norm_num) le_rfl,fun no ↦ price (gain no) (by norm_num) (by norm_num),
        fun _ no ↦ price (gain no) (by norm_num) le_rfl⟩
    · let S := exceptional true Q B V
      have non : ray true Q B V≠0 := by
        rw [show ray true Q B V=extendVec ι (ray true P b H) from ray_extend ..]
        intro zero; apply free; funext i; exact (map_eq_zero ι).mp (congrFun zero i)
      apply threeRows S ∅ G ((exceptional_complexity _ Q B V hB hV non).enlarge (by decide)) ec
        (exceptional_codim Q B V (regular_extend ι P reg) qr) (Or.inl rfl)
      intro z
      obtain ⟨all,off⟩ := raySlicedSum_rows hom P b H hb hH model ψ nt odd true (fun _ ↦ row) free (front (n:=8) z) (back (m:=8) z)
      rw [pack] at off
      rw [rank] at all off
      exact ⟨price all (by norm_num) (by norm_num),fun _ ↦ price all (by norm_num) (by norm_num),
        fun no _ ↦ price (off (fun inside ↦ no (exceptional_extend ι true P b H z inside))) (by norm_num) (by norm_num)⟩
  · have rank : P.M₀.rank=2 := by simpa using P.M₀.rank_of_isUnit (P.M₀.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr singular))
    by_cases free : ray false P b H=0
    · let S := MovingEightFreeRay.joint false Q B V
      let T := deep (P.M₀⁻¹.map ι) Q B V
      have cod : codimAtLeast S 3 := by
        obtain gone | ⟨_,d⟩ := joint_rankTwo_codim Q B V (hB 1) hV nV
        · exact Or.inl gone
        · exact Or.inr ⟨by decide,d.trans (by norm_num)⟩
      apply threeRows S T G (jc _) (deep_complexity _ Q B V hB hV) cod (deep_rankTwo_codim _ Q B V (hB 1) hV nV)
      intro z
      obtain ⟨all,offS,offT⟩ := rankTwo_joint_rows hom P singular b H hb hH model ψ nt odd free (front (n:=8) z) (back (m:=8) z)
      rw [pack] at offS offT
      have middle (no : ¬geomGrid T z) := offT (fun inside ↦ no (deep_extend ι _ P b H z inside))
      have small (no : ¬geomGrid S z) := offS (fun inside ↦ no (joint_extend ι false P b H z inside))
      have high : ‖G z‖≤1*q^(5:ℝ) := by simpa only [Real.rpow_ofNat,one_mul] using all
      refine ⟨price high (by norm_num) le_rfl,fun no ↦ (middle no).trans ?_,fun no _ ↦ ?_⟩
      · change q^4*(16+3*Real.sqrt q)≤19*q^(9/2:ℝ)
        rw [show (9/2:ℝ)=4+1/2 by norm_num,Real.rpow_add (by positivity),Real.rpow_ofNat,←Real.sqrt_eq_rpow]
        have sq := Real.one_le_sqrt.mpr qone
        nlinarith [mul_nonneg (show 0≤q^4 by positivity) (sub_nonneg.mpr sq)]
      · apply price (a:=4) (c:=1) _ (by norm_num) le_rfl
        simpa only [Real.rpow_ofNat,one_mul] using small no
    · apply threeRows ∅ ∅ G ec ec (Or.inl rfl) (Or.inl rfl)
      intro z
      have bound := (raySlicedSum_rows hom P b H hb hH model ψ nt odd false (by simp) free (front (n:=8) z) (back (m:=8) z)).1
      rw [rank] at bound
      exact ⟨price bound (by norm_num) (by norm_num),fun _ ↦ price bound (by norm_num) (by norm_num),
        fun _ _ ↦ price bound (by norm_num) (by norm_num)⟩

end DimensionGrowth.MovingEightRaySupports
