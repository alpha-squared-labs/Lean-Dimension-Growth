/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayGrid
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayPointRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalDeletedRays
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreRankTwo
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRowTheorem
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The completed deleted-ray table for the count for pencils regular modulo the common radical,
with constants chosen before the finite field, and its two consequences for the original
number-field height. -/
public noncomputable section
open Matrix Module MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] [Fintype k] {N m : ℕ}

private theorem output_active [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k N) (F : Poly k (N+2))
    (hom : F.IsHomogeneous 3) (full : effective F=N+2) (width : m+finrank k P.commonRadical=N) (positive : m < N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) :
    ∃ a∈P.commonRadical,radicalOutput P a≠0 := by
  let E := splitEndpointCoordinates k N 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have eq := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at eq
    rwa [E.symm_apply_apply] at eq⟩
  have ind := P.commonRadical_output_ne_zero_of_translations (fun h ↦ vertex_of_cubic_translations hom h) full frame
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank k P.commonRadical))
  exact ⟨a,ha,ind a ha na⟩

private theorem permitted_dimension (P : Pencil k N) (width : m+finrank k P.commonRadical=N) (positive : m < N)
    (γ : Point k 2) (sing : γ∈deletedDirections P) : finrank k (rayFrequencySpace P γ.rep)+1≤N := by
  let q := γ.rep
  let A := P.matrix q
  let b := fun i ↦ eval q (P.b i)
  let R := radicalRestriction A b
  have dims := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
  have sub : P.commonRadical≤A.mulVecLin.ker := iInf_le _ q
  have size : finrank k P.commonRadical ≤ finrank k A.mulVecLin.ker := Submodule.finrank_mono sub
  change A.rank+finrank k A.mulVecLin.ker=N at dims
  change m+finrank k P.commonRadical=N at width
  have le : A.rank ≤ m := by omega
  by_cases zero : R=0
  · have d : finrank k (rayFrequencySpace P q)=A.rank := (rayFrequencySpace_finrank P q).trans (ite_eq_left zero)
    change finrank k (rayFrequencySpace P q)+1≤N;omega
  have d : finrank k (rayFrequencySpace P q)=A.rank+1 := (rayFrequencySpace_finrank P q).trans (ite_eq_right zero)
  have lt : A.rank < m := by
    by_contra! large
    have ker : A.mulVecLin.ker=P.commonRadical := (rank_iff_kernel P width q).mp (le_antisymm le large)
    apply zero
    ext y
    have van : eval q (radicalOutput P y.val)=0 := by
      by_contra nz
      exact (mem_deletedDirections P γ).mp sing ⟨ker,y.val,ker ▸ y.property,nz⟩
    rw [output_eval] at van
    exact van
  change finrank k (rayFrequencySpace P q)+1≤N
  omega

/-- The four singular-ray strata cover every rational direction deleted
by the joint maximum-rank and common-radical-output condition. -/
theorem deletedRayRows_proof (N : ℕ) (wide : 7≤N) : deletedRayRows N := by
  obtain ⟨b₀,flat⟩ := deletedRayGrid_support N
  have charts (i : Fin N) := rayFrequencySupport N i (by omega)
  choose b₁ chart using charts
  let n := N+2
  let B := max ((n+n)+1) (max b₀ (univ.sup b₁))
  let d := n+n+Fintype.card (Fin 4)*(n+n+B)+Fintype.card (Fin 4)
  let C := 2*(N+2)+11
  refine ⟨n+n+(N+2)*d,C*(N+2),3,?_⟩
  intro k _ _ char large m four positive small P F geo full width model peak minimum ψ nt
  have nz (s : ℕ) (pos : 0 < s) (upper : s≤3) : (s:k)≠0 := fun zero ↦
    (upper.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k s).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have card : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨p,_,rp,_⟩ := peak
  have active := output_active P F geo.1 full width positive model
  have div := rayDivisor_of_active P width ⟨p,rp⟩ active
  have cap := (deletedDirections_card P width ⟨p,rp⟩ active).trans (by omega : m+2≤N+2)
  have divN : rayDivisor P (N+2) := by
    obtain ⟨D,hom,nzD,cut⟩ := div
    let f : Poly k 2 := X 0
    have hf : f.IsHomogeneous 1 := isHomogeneous_X k _
    have hdeg := hom.mul (hf.pow (N-m))
    simp only [one_mul] at hdeg
    refine ⟨D*f^(N-m),(show m+2+(N-m)=N+2 by omega) ▸ hdeg,
      mul_ne_zero nzD (pow_ne_zero _ (MvPolynomial.X_ne_zero _)),fun v good ↦ cut _ ?_⟩
    rw [map_mul,mul_ne_zero_iff] at good
    exact good.1
  let G (γ : Point k 2) (z : Vec k (n+n)) := if front z=0 then 0 else deletedOneRay ψ F P γ (front z) (back z)
  have each (γ : Point k 2) (sing : γ∈deletedDirections P) : fitsFifth (G γ) C d := by
    let q := γ.rep
    let A := P.matrix q
    let r := A.rank
    let W := rayFrequencySpace P q
    let e := finrank k W
    let R := radicalRestriction A (fun i ↦ eval q (P.b i))
    let twist := @decide (R≠0) (@instDecidableNot (R=0) (Classical.propDecidable _))
    have rd : e=if twist then r+1 else r := by
      by_cases zero : R=0
      · have eq : e=r := (rayFrequencySpace_finrank P q).trans (ite_eq_left zero)
        simpa [twist,zero] using eq
      · have eq : e=r+1 := (rayFrequencySpace_finrank P q).trans (ite_eq_right zero)
        simpa [twist,zero] using eq
    have size : e+1≤N := permitted_dimension P width positive γ sing
    let i : Fin N := ⟨e,by omega⟩
    obtain ⟨U,cU,dU,single⟩ := chart i k F geo.1 W rfl
    obtain ⟨b,bq⟩ : ∃ b : Vec k N,R=0 → A *ᵥ b=fun i ↦ eval q (P.b i) := by
      by_cases zero : R=0
      · obtain ⟨b,hit⟩ := (radicalRestriction_zero_iff A ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp zero
        exact ⟨b,fun _ ↦ hit⟩
      · exact ⟨0,fun eq ↦ (zero eq).elim⟩
    have original (z : Vec k (N+2)) : eval z F=quad (P.matrix (back z)) (front z)+
        dot (fun i ↦ eval (back z) (P.b i)) (front z)+eval (back z) P.C := by
      exact (congrArg (fun x ↦ eval x F) (show Fin.append (front (n:=2) z) (back (m:=N) z)=z from Fin.append_castAdd_natAdd)).symm.trans (model _ _)
    have per := flat k card F geo.1 P full original q γ.rep_ne_zero W le_sup_left
      (mem_sup_right (mem_span_singleton_self _)) b
    obtain ⟨S,cS,dS,free⟩ := per false
    obtain ⟨T,cT,dT,cut⟩ := per true
    let V : Fin 4 → Set (Vec (Alg k) (n+n)) := ![Set.univ,U,S,T]
    let row := singularRow N r e twist
    have budget := singularRow_budget wide (groundRank P minimum q γ.rep_ne_zero) size twist rd
    apply fitsFifth_of_finiteSupports (n:=n) (b:=B) row V _ _ (fun j ↦ (budget j).1) (fun j ↦ (budget j).2)
    · intro j
      fin_cases j
      · let whole : Chart (Alg k) (n+n) := ⟨[],[]⟩
        exact ⟨by dsimp [B];omega,[whole],by simp [B],by simp [whole,Chart.bounded],by simp [V,whole,Chart.carrier]⟩
      · exact cU.enlarge ((le_sup (f:=b₁) (mem_univ i)).trans ((le_max_right ..).trans (le_max_right ..)))
      · exact cS.enlarge ((le_max_left ..).trans (le_max_right ..))
      · exact cT.enlarge ((le_max_left ..).trans (le_max_right ..))
    · intro j
      fin_cases j
      · exact Or.inr ⟨Nat.zero_le _,by simp [V,row,singularRow,affineDim_univ]⟩
      · exact dU
      · exact (by simpa only [Bool.false_eq_true,ite_false,add_zero] using dS : codimAtLeast S (2*(N-e)))
      · exact dT
    · intro z
      have bd := deletedOneRay_pointRow ψ nt (by omega) F geo.1 P (m:=N) divN model γ sing b bq U S T single
        (fun test ↦ by cases test;exact free;exact cut) z
      obtain ⟨j,hit,est⟩ := bd
      refine ⟨j,hit,?_⟩
      rw [show (C:ℝ)=2*((N:ℝ)+2)+11 by dsimp [C];push_cast;ring]
      exact est
  have total := sumRayTables (n:=n) (by dsimp [n];omega) (deletedDirections P) G (Nat.cast_nonneg C) d each
  have bound := (total.monoConstant (mul_le_mul_of_nonneg_left (show ((deletedDirections P).card:ℝ)≤(N+2:ℕ) by exact_mod_cast cap)
    (Nat.cast_nonneg C))).enlarge (Nat.add_le_add_left (Nat.mul_le_mul_right d cap) (n+n))
  push_cast at bound ⊢
  convert bound using 2
  rename_i z
  by_cases gone : front (m:=n) (n:=n) z=0
  · simp [G,gone]
  · simp only [G,gone,ite_false]
    exact deletedPart_eq_raySum ψ F P _ _

theorem largeRegularModuloRadical_proof (ordinary : Claim.largeRegularPencil) (seven : Claim.cubicSevenfolds) :
    Claim.largeRegularModuloRadical :=
  largeRegularModuloRadical_of_deletedRays ordinary seven deletedRayRows_proof

end DimensionGrowth.RegularRadical
