/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorEndpoint
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroMarkedFactors
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointDivisorReduction
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricLocalRowsOriginal
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLowRank
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair

/-! The quadric-span count in effective rank at least ten on the split exceptional flag in
coordinates adapted to the original hyperplane, span and radical. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

variable {k : Type} [Field k]

theorem commonFactor_binaryOutputRank {N : ℕ} (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (l : Dual k (Vec k 3)) (off : ∃ z : Vec k 2, l (flagTailLift z)≠0)
    (L : Vec k N →ₗ[k] Vec k 3) (out : ∀ t, L (quadricZeroCentreOutputs B t)=l t • t) :
    2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) := by
  let Q := quadricZeroCentreRestriction B
  let W := (binaryMomentRows Q).mulVecLin.range
  let T := W.map L
  let J : Vec k 2 →ₗ[k] Vec k 3 := flagTailLift
  have nonzero_mem (z : Vec k 2) (nz : l (J z)≠0) : J z∈T := by
    have value (i) : eval z (Q i)=eval (J z) (B i) := eval_linearPullback .. 
    have on : quadricZeroCentreOutputs B (J z)∈W := ⟨binaryMomentValue z,funext fun i ↦
      (binaryMomentRows_eval Q (fun j ↦ homogeneous_linearPullback _ (bh j)) z i).symm.trans (value i)⟩
    have multiple : l (J z) • J z∈T := ⟨_,on,out (J z)⟩
    simpa [nz] using T.smul_mem (l (J z))⁻¹ multiple
  obtain ⟨a,na⟩ := off
  have all : J.range≤T := by
    rintro _ ⟨z,rfl⟩
    by_cases zero : l (J z)=0
    · have on := nonzero_mem (z+a) (by simpa [map_add,zero] using na)
      simpa only [map_add,add_sub_cancel_right] using T.sub_mem on (nonzero_mem a na)
    · exact nonzero_mem z zero
  have inj : Function.Injective J := fun z w eq ↦ funext fun i ↦ by
    simpa [J,flagTailLift] using congrFun eq i.succ
  have low := Submodule.finrank_mono all
  rw [LinearMap.finrank_range_of_inj inj,finrank_fin_fun] at low
  exact low.trans ((Submodule.finrank_map_le ..).trans (quadricZeroCentre_binaryColumn_rank Q))

private theorem rank_on_section (B : Fin 7 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (l : Dual k (Vec k 3)) (off : ∃ z : Vec k 2, l (flagTailLift z)≠0)
    (L : Vec k 7 →ₗ[k] Vec k 3) (out : ∀ t, L (quadricZeroCentreOutputs B t)=l t • t) :
    2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) :=
  commonFactor_binaryOutputRank B bh l off L out

/-- The complete nonopposite scalar table on the actual three-hyperplane
open. Both components of the split pair are retained in the endpoint test. -/
theorem split_marked_nonopposite :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], 3<Fintype.card k →
      ∀ (F : Poly k (7+3)), F.IsHomogeneous 3 → effective F=10 →
      ∀ (M : Mat k 7), M.IsSymm → M.rank=4 → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      let H₀ := coordinateHyperplane k ((0 : Fin 3).natAdd 7)
      let H := baseSpace H₀
      ∀ (A S : Submodule (Alg k) (Vec (Alg k) (7+3))), S≤H →
      (∀ x : Vec k 7, extendVec (algebraMap k (Alg k)) (Fin.append x (0 : Vec k 3)) ∈ S) →
      (∀ c : Vec k 7, M *ᵥ c=0 → extendVec (algebraMap k (Alg k)) (Fin.append c (0 : Vec k 3)) ∈ A) →
      ∀ (pair : SplitQuadricEndpointPair (geometric F) A S H 4) (ψ : AddChar k ℂ), ψ≠1 →
      let O := quadricMarkedEndpointOpen (geometric F) A S H 4 (some pair)
      fitsFifth (fun z : Vec k (10+10) ↦ if geomGrid (sectionVertex (geometric F) H) (front z) then 0 else
        scalarPiece ψ F {a | geomGrid O a} (fun _ _ u r ↦ u*r*(u+r)≠0) (front z) (back z)) 10 b := by
  classical
  obtain ⟨a,zero⟩ := zeroCentre_marked_rows
  obtain ⟨b,regular⟩ := split_marked_original
  refine ⟨a+b,?_⟩
  intro k _ _ _ _ size F cub full M sym rk B bh C model H₀ H A S sh tang rad pair ψ nt O
  have hd : finrank (Alg k) H+1=10 := pair.otherFlag.2.2.1
  let lift (t : Vec k 3) := Fin.append (0 : Vec k 7) t
  have onSection (t) : geomGrid (H : Set _) (lift t) ↔ t 0=0 := by
    change lift t ∈ planeFieldPoints k (baseSpace H₀) ↔ _
    rw [show planeFieldPoints k (baseSpace H₀)=H₀ from planeFieldPoints_extension H₀]
    change Fin.append (0 : Vec k 7) t (Fin.natAdd 7 0)=0 ↔ _
    rw [Fin.append_right]
  obtain ⟨l,j,L,_,first,second,_,out,cylinder⟩ :=
    split_factor_coordinates size F cub full M sym rk B bh C model A S H sh tang rad pair
  have off : ∃ z : Vec k 2, l (flagTailLift z)≠0 := by
    by_contra! van
    apply pair.firstOff
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_eq _ (by have := pair.firstHyperplane; omega)
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    let d := front (m:=7) (n:=3) y
    let p := back (m:=7) (n:=3) y
    have py : p 0=0 := hy
    have recover : flagTailLift (Fin.tail p)=p := by
      funext i; cases i using Fin.cases with
      | zero => simpa [flagTailLift] using py.symm
      | succ i => simp [flagTailLift,Fin.tail]
    have normal := (first p).mp (recover ▸ van (Fin.tail p))
    let T := planeFieldPoints k pair.first
    have tmem : Fin.append d (0 : Vec k 3)∈T := pair.firstNormal (tang d)
    have pmem : lift p∈T := normal
    have eq : Fin.append d (0 : Vec k 3)+lift p=y := by
      rw [←show Fin.append d p=y from Fin.append_castAdd_natAdd]
      funext i;cases i using Fin.addCases (m:=7) (n:=3) <;> simp [lift,-Fin.natAdd_eq_addNat]
    exact eq ▸ T.add_mem tmem pmem
  have rank := rank_on_section B bh l off L out
  have base (z : Vec k 2) (van : ∀ i,eval z (quadricZeroCentreRestriction B i)=0) :
      l (flagTailLift z)=0 ∧ j (flagTailLift z)=0 := by
    let t := flagTailLift z
    have none : quadricZeroCentreOutputs B t=0 := funext fun i ↦ by
      change eval (flagTailLift z) (B i)=0
      rw [←eval_linearPullback]; exact van i
    have eq := out t
    rw [none,map_zero,eq_comm,smul_eq_zero] at eq
    have lt : l t=0 := eq.elim id (fun h ↦ by rw [h,map_zero])
    have ht := (onSection t).mpr (by simp [t,flagTailLift])
    have joint : extendVec (algebraMap k (Alg k)) (lift t)∈pair.first ⊓ H := ⟨(first t).mp lt,ht⟩
    rw [pair.sameSection] at joint
    exact ⟨lt,(second t).mpr joint.1⟩
  let U := {t : Vec k 3 | t 0≠0 ∧ l t≠0 ∧ j t≠0}
  have mask : {y | geomGrid O y}={y : Vec k (7+3) | back (m:=7) y∈U} := by
    rw [cylinder]
    ext y
    let t := back (m:=7) (n:=3) y
    change (¬geomGrid (H : Set _) (lift t) ∧ ¬geomGrid (pair.first : Set _) (lift t) ∧
      ¬geomGrid (pair.second : Set _) (lift t)) ↔ _
    rw [onSection,←first,←second];rfl
  have sum := fitsFifth_add (by norm_num : (0:ℝ)≤7) (by norm_num : (0:ℝ)≤3)
    (zero k size F cub full M sym B bh rank C model l j base ψ nt)
    (regular k size F cub full M sym rk B bh C model A S H sh tang rad pair ψ nt)
  rw [show (7:ℝ)+3=10 by norm_num] at sum
  apply sum.of_norm_le
  intro x
  let h : Vec k (7+3) := front x
  let w : Vec k (7+3) := back x
  let R := quadricRegularCentreScalarPiece F U ψ (front h) (front w) (back h) (back w)
  let Z := quadricZeroCentreScalarPieceOn F (fun _ ↦ True) U ψ (front h) (front w) (back h) (back w)
  by_cases gone : geomGrid (sectionVertex (geometric F) H) h
  · simp only [show geomGrid (sectionVertex (geometric F) H) (front x) from gone,ite_true,norm_zero]
    exact norm_nonneg _
  simp only [show ¬geomGrid (sectionVertex (geometric F) H) (front x) from gone,ite_false]
  rw [mask]
  have join := quadricCentre_original_partition F U ψ (front h) (front w) (back h) (back w)
  rw [show Fin.append (front (m:=7) h) (back (m:=7) h)=h from Fin.append_castAdd_natAdd,
    show Fin.append (front (m:=7) w) (back (m:=7) w)=w from Fin.append_castAdd_natAdd] at join
  have reg : R=scalarPiece ψ F {y | back y∈U} (fun a t u r ↦ u*r*(u+r)≠0 ∧
      quadricCentreCoefficient (back (m:=7) t) (back (m:=7) a) u r≠0) h w := by
    dsimp only [R,quadricRegularCentreScalarPiece]
    rw [show Fin.append (front (m:=7) h) (back (m:=7) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=7) w) (back (m:=7) w)=w from Fin.append_castAdd_natAdd]
    rfl
  exact le_of_eq (congrArg norm (join.trans (congrArg (Z+·) reg)))

/-- Pull back the fixed split divisor and its nonopposite row through
the actual quotient in the original variables, including its vertex. -/
theorem split_marked_original_rows (n : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], 3<Fintype.card k →
      ∀ (G : Poly k (7+3)), G.IsHomogeneous 3 → effective G=10 →
      ∀ (M : Mat k 7), M.IsSymm → M.rank=4 → ∀ (B : Fin 7 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t) →
      let H₀ := coordinateHyperplane k ((0 : Fin 3).natAdd 7)
      let H := baseSpace H₀
      ∀ (A S : Submodule (Alg k) (Vec (Alg k) (7+3))), S≤H →
      (∀ x : Vec k 7, extendVec (algebraMap k (Alg k)) (Fin.append x (0 : Vec k 3)) ∈ S) →
      (∀ c : Vec k 7, M *ᵥ c=0 → extendVec (algebraMap k (Alg k)) (Fin.append c (0 : Vec k 3)) ∈ A) →
      ∀ (pair : SplitQuadricEndpointPair (geometric G) A S H 4) (L : Vec k n →ₗ[k] Vec k 10),
      Function.Surjective L →
      let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
      let O := P ⁻¹' quadricMarkedEndpointOpen (geometric G) A S H 4 (some pair)
      let F := linearPullback L G
      let H' := baseSpace (H₀.comap L)
      admissibleOpen H' O b ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 →
        fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) H') (front z) then 0 else
          scalarPiece ψ F {a | geomGrid O a} (fun _ _ u r ↦ u*r*(u+r)≠0) (front z) (back z)) 10 b := by
  classical
  obtain ⟨a,eff⟩ := split_marked_nonopposite
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 10 n a
  refine ⟨max (n+14) d,?_⟩
  intro k _ _ _ _ size G cub full M sym rk B bh C model H₀ H A S sh tang rad pair L onto P O F H'
  let O₀ := quadricMarkedEndpointOpen (geometric G) A S H 4 (some pair)
  have adm := admissibleOpen_quotientPreimage L pair.admissible (geometricQuotient_surjective L onto)
  obtain ⟨cm,V,marked,len,hyper,mask,stable⟩ := adm
  have hh : H'=H.comap P := baseSpace_quotientComap L onto H₀
  refine ⟨⟨cm.enlarge (le_max_left ..),V,hh ▸ marked,len.trans (le_max_left ..),hyper,mask,stable⟩,?_⟩
  intro ψ nt
  let U := {y : Vec k 10 | geomGrid O₀ y}
  let E := {h : Vec k 10 | geomGrid (sectionVertex (geometric G) H) h}
  let keep := fun (_ _ : Vec k 10) (u r : k) ↦ u*r*(u+r)≠0
  have bound := lift k L onto ψ nt G U E keep 10 (by norm_num)
    (eff k size G cub full M sym rk B bh C model A S sh tang rad pair ψ nt)
  have original : {x : Vec k n | geomGrid O x}=L ⁻¹' U := by
    ext x
    change P (extendVec (algebraMap k (Alg k)) x)∈O₀ ↔ extendVec (algebraMap k (Alg k)) (L x)∈O₀
    rw [show P (extendVec (algebraMap k (Alg k)) x)=_ from geometricQuotient_extendVec L x]
  have vertex (h : Vec k n) : geomGrid (sectionVertex (geometric F) H') h ↔ L h∈E :=
    geomGrid_sectionVertex_surjectiveQuotient L onto rfl H₀ h
  rw [original]
  apply (bound.enlarge (le_max_right ..)).of_norm_le
  intro z
  rw [if_congr (vertex (front z)) rfl rfl]

end DimensionGrowth.QuadricRegularFactor
