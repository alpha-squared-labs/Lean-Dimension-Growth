/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreFixedDirection
import Mathlib.Combinatorics.Nullstellensatz
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! For an effective pencil with a rank-two marked member, a rank below
five that admits stationary shifts forces a common radical plane. Its
independent binary outputs vanish together along at most one rational line. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open RegularRadical MovingRadical MovingEightPair Pencil.ZeroCentre

theorem pencil_commonRadical_dim_twoSilent {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {m : ℕ}
    (P : Pencil k m) (card : 3≤Fintype.card k) (ind : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0)
    (s p : Vec k 2) (apart : s 0*p 1-s 1*p 0≠0)
    (hs : ∀ a∈P.commonRadical,eval s (radicalOutput P a)=0) (hp : ∀ a∈P.commonRadical,eval p (radicalOutput P a)=0) :
    finrank k P.commonRadical≤1 := by
  let v : Vec k m := fun i ↦ eval (s+p) (P.b i)
  let Z := (dotProductEquiv k (Fin m) v).comp P.commonRadical.subtype
  have inj : Function.Injective Z := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    change (x:Vec k m)=0
    by_contra nz
    apply ind x x.property nz
    let Q := radicalOutput P x
    have hom := output_hom P (x : Vec k m)
    have one : eval s Q=0 := hs x x.property
    have two : eval p Q=0 := hp x x.property
    have both : eval (s+p) Q=0 := by rw [show Q=radicalOutput P x from rfl,output_eval];exact hx
    have inc := quadric_normalIncrement hom s p
    change eval (s+p) Q=eval s Q+_+eval p Q at inc
    rw [both,one,two,zero_add,add_zero] at inc
    apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ ↦ Finset.univ)
    · intro i
      exact ((degreeOf_le_totalDegree _ _).trans hom.totalDegree_le).trans_lt (by simpa using (show 2<Fintype.card k by omega))
    intro t _
    obtain ⟨a,b,rfl⟩ := Pencil.parameterCoordinates s p apart t
    rw [quadric_normalIncrement hom,hom.eval_smul,hom.eval_smul,one,two,mul_zero,mul_zero,zero_add,add_zero,
      mulVec_smul,smul_dotProduct,dotProduct_smul,←inc,smul_zero,smul_zero]
  simpa using Z.finrank_le_finrank_of_injective inj

/-- Every binary displacement is covered, including the borderline four
tangential pivots at width eight. The prescribed radial endpoint set can
contain the whole exceptional line. -/
theorem pencilZeroCentre_rankTwo (m : ℕ) (eight : 8≤m) : ∃ A B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], 3≤Fintype.card k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)), F.IsHomogeneous 3 → effective F=m+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    P.M₁.rank≤2 → ∀ (M : Vec k 2 → Prop), (∀ (c : k),c≠0 → ∀ t,M (c • t) ↔ M t) →
    (∀ t,M t → t 0≠0) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=m+2) (fun z ↦ zeroOn ψ F M (front z) (back z)) A B := by
  classical
  obtain ⟨A,b,reg⟩ := pencilZeroCentre_rankOrActive m (by omega)
  obtain ⟨d,fixed⟩ := pencilZeroCentre_fixedDirection m (by omega)
  refine ⟨A+5,b+d,?_⟩
  intro k _ _ _ _ card P F hom full model two M radial off ψ nt
  let good (t : Vec k 2) := 5≤(P.matrix t).rank ∨ ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0
  by_cases all : ∀ t,M t → good t
  · apply ((reg k card P F hom model M radial all ψ nt).enlarge (Nat.le_add_right b d)).monoConstant
    exact_mod_cast (Nat.le_add_right A 5)
  push Not at all
  obtain ⟨s,ms,bad⟩ := all
  have silent : (P.matrix s).rank<5 ∧ ∀ a∈P.commonRadical,eval s (radicalOutput P a)=0 := by
    simpa [good,not_or,not_le] using bad
  have hs := off s ms
  have ns : s≠0 := fun h ↦ hs (h ▸ rfl)
  have upper := pencil_commonRadical_dim_atSilent P hom full model s hs silent.2
  have cost := pencil_independentMember_rankCost P s hs
  have four : 4≤(P.matrix s).rank := by omega
  have plane : 2≤finrank k P.commonRadical := by omega
  let E := splitEndpointCoordinates k m 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have h := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at h
    rwa [E.symm_apply_apply] at h⟩
  have independent := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  let det (p : Vec k 2) := s 0*p 1-s 1*p 0
  let U (p : Vec k 2) := M p ∧ det p≠0
  let V (p : Vec k 2) := M p ∧ det p=0
  have linear (c : k) (p : Vec k 2) : det (c • p)=c*det p := by
    dsimp [det];ring
  have ru (c : k) (nc : c≠0) (p : Vec k 2) : U (c • p) ↔ U p := by
    simp [U,linear,nc,radial c nc p]
  have rv (c : k) (nc : c≠0) (p : Vec k 2) : V (c • p) ↔ V p := by
    simp [V,linear,nc,radial c nc p]
  have first := reg k card P F hom model U ru (by
    intro p hp
    by_contra! low
    have cost := pencil_commonRadical_dim_twoSilent P card independent s p hp.2 silent.2 low.2
    omega) ψ nt
  have last := fixed k card P F hom model s ns four V rv (by
    intro p hp
    refine ⟨p 0/s 0,div_ne_zero (off p hp.1) hs,?_⟩
    funext i
    have cross := sub_eq_zero.mp hp.2
    fin_cases i
    · change p 0=(p 0/s 0)*s 0
      field_simp
    · change p 1=(p 0/s 0)*s 1
      field_simp
      linear_combination cross) ψ nt
  have sum := fitsFifth_add (Nat.cast_nonneg A) (by norm_num : (0:ℝ)≤5) first last
  rw [Nat.cast_add,Nat.cast_ofNat]
  convert sum using 1
  funext z
  let h := front (m:=m+2) (n:=m+2) z
  let w := back (m:=m+2) (n:=m+2) z
  change zeroOn ψ F M h w=zeroOn ψ F U h w+zeroOn ψ F V h w
  have formula (W : Vec k 2 → Prop) (rW : ∀ (c : k),c≠0 → ∀ t,W (c • t) ↔ W t) :=
    zeroPieceOn_formula (by omega : 2≤m) ψ nt hom P model W rW h w
  rw [show zeroOn ψ F M h w=_ from formula M radial,show zeroOn ψ F U h w=_ from formula U ru,
    show zeroOn ψ F V h w=_ from formula V rv]
  by_cases on : M (back (m:=m) (n:=2) h) <;> by_cases atS : det (back (m:=m) (n:=2) h)=0 <;> simp [U,V,on,atS]

end DimensionGrowth
