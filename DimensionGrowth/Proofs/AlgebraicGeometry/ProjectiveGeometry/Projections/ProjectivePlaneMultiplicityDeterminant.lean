/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ProjectivePointMultiplicity
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Tactic

/-! The local plane determinant on integral projective representatives.
Normalization at a unit coordinate, comparison of residue fields, and
contraction of the prime power preserve the original determinant. -/

public noncomputable section
open MvPolynomial Matrix IsLocalRing
open scoped Classical
namespace DimensionGrowth

theorem pointOrderAtLeast_map_iff {k E : Type} [Field k] [Field E] {n : ℕ}
    (φ : k →+* E) (F : Poly k n) (b : Vec k n) (m : ℕ) :
    pointOrderAtLeast (MvPolynomial.map φ F) (φ ∘ b) m ↔ pointOrderAtLeast F b m := by
  change affineTranslate _ _ ∈ _ ↔ affineTranslate _ _ ∈ _
  rw [←affineTranslate_map,mem_pow_idealOfVars_iff',mem_pow_idealOfVars_iff']
  simp only [coeff_map,map_eq_zero]

private theorem pointOrder_scale {k : Type} [Field k] {n δ m : ℕ} (F : Poly k n)
    (hom : F.IsHomogeneous δ) (b : Vec k n) (a : k) (na : a≠0)
    (high : pointOrderAtLeast F b m) : pointOrderAtLeast F (a • b) m := by
  let I := idealOfVars (Fin n) k
  let w (i : Fin n) : Poly k n := C a⁻¹ * X i
  let z (i : Fin n) := w i + C (b i)
  have inside (i) : w i ∈ I := I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))
  have val : aeval (R:=k) w (affineTranslate b F) ∈ I^m :=
    variablePower_eval₂_le C w I inside m (Ideal.mem_map_of_mem _ high)
  change aeval (R:=k) w (aeval (fun i ↦ X i + C (b i)) F)∈I^m at val
  rw [comp_aeval_apply] at val
  simp only [map_add,aeval_X,aeval_C,algebraMap_eq] at val
  have coords : a • z = fun i ↦ X i + C ((a • b) i) := by
    funext i
    simp only [Pi.smul_apply,z,w,smul_eq_C_mul,smul_eq_mul,mul_add,←mul_assoc,←map_mul,
      mul_inv_cancel₀ na,map_one,one_mul]
  change aeval _ F∈I^m
  rw [←coords,hom.aeval_smul,smul_eq_C_mul]
  exact (I^m).mul_mem_left _ val

theorem pointOrderAtLeast_smul_iff {k : Type} [Field k] {n δ : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous δ) (b : Vec k n) (a : k) (na : a≠0) (m : ℕ) :
    pointOrderAtLeast F (a • b) m ↔ pointOrderAtLeast F b m := by
  refine ⟨fun high ↦ ?_,pointOrder_scale F hom b a na⟩
  simpa only [smul_smul,inv_mul_cancel₀ na,one_smul] using
    pointOrder_scale F hom (a • b) a⁻¹ (inv_ne_zero na) high

/-- If a point of the reduced hypersurface fails the chosen high-multiplicity
test, its exact positive multiplicity is below that cutoff. -/
theorem exists_exactPointOrder_below {k : Type} [Field k] {n m : ℕ} (F : Poly k n) (b : Vec k n)
    (on : eval b F=0) (low : ¬pointOrderAtLeast F b m) :
    ∃ μ : ℕ, 0<μ ∧ μ<m ∧ pointOrderAtLeast F b μ ∧ ¬pointOrderAtLeast F b (μ+1) := by
  let f := affineTranslate b F
  change f∉idealOfVars (Fin n) k^m at low
  rw [mem_pow_idealOfVars_iff] at low
  push Not at low
  obtain ⟨v,hv,small⟩ := low
  obtain ⟨d,hd,minimum⟩ := f.support.exists_min_image (fun w ↦ w.degree) ⟨v,hv⟩
  have constant : f.coeff 0=0 := by
    simpa only [f,eval_zero,constantCoeff_eq,zero_add,on] using affineTranslate_eval b 0 F
  have positive : 0<d.degree := by
    by_contra! zero
    have eq : d=0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    exact mem_support_iff.mp hd (eq ▸ constant)
  exact ⟨d.degree,positive,(minimum v hv).trans_lt small,(mem_pow_idealOfVars_iff ..).mpr minimum,
    fun higher ↦ (Nat.not_succ_le_self _) ((mem_pow_idealOfVars_iff _ f).mp higher d hd)⟩

/-- Normalization at a unit chart coordinate preserves the determinant
valuation in every positive projective hypersurface dimension. -/
theorem projectiveHypersurface_localMultiplicityDet {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {n δ s μ t : ℕ} (dim : 0<n) (F : Poly R (n+2)) (hom : F.IsHomogeneous δ)
    (x : Fin s → Vec R (n+2)) (on : ∀ i, eval (x i) F=0) (b : Vec (ResidueField R) (n+2)) (nb : b≠0)
    (repr : ∀ i, ∃ a : ResidueField R, a≠0 ∧ residue R ∘ x i=a • b) (pos : 0<μ)
    (order : pointOrderAtLeast (MvPolynomial.map (residue R) F) b μ)
    (exactOrder : ¬pointOrderAtLeast (MvPolynomial.map (residue R) F) b (μ+1))
    (p : Fin s → Poly R (n+2)) (deg : ∀ l, (p l).IsHomogeneous t) :
    ∃ v : ℕ, (of fun i l ↦ eval (x i) (p l)).det ∈ maximalIdeal R^v ∧ hypersurfaceMultiplicityGain n s μ≤v := by
  let red := residue R
  obtain ⟨j,bj⟩ : ∃ j, b j≠0 := by by_contra! h; exact nb (funext h)
  choose a ha using fun l ↦ residue_surjective (b l)
  choose c nc hc using repr
  have pivot (i : Fin s) : IsUnit (x i j) := (residue_ne_zero_iff_isUnit _).mp
    ((congrFun (hc i) j).trans_ne (mul_ne_zero (nc i) bj))
  let u (i : Fin s) : R := a j * ↑((pivot i).unit⁻¹)
  have unit (i) : IsUnit (u i) := ((residue_ne_zero_iff_isUnit _).mp ((ha j).trans_ne bj)).mul
    (pivot i).unit⁻¹.isUnit
  have normalize (i) : u i*x i j=a j := by
    dsimp only [u]
    rw [mul_assoc,(pivot i).val_inv_mul,mul_one]
  have scalar (i) : red (u i)*c i=1 := by
    apply mul_right_cancel₀ bj
    rw [one_mul,mul_assoc,←show red (x i j)=c i*b j from congrFun (hc i) j,←map_mul,normalize,ha]
  have residues (i l) : red (u i*x i l)=b l := by
    rw [map_mul,show red (x i l)=c i*b l from congrFun (hc i) l,←mul_assoc,scalar,one_mul]
  let z (i : Fin s) (l : Fin (n+1)) := u i*x i (j.succAbove l)-a (j.succAbove l)
  have centre (i l) : z i l∈maximalIdeal R := (residue_eq_zero_iff _).mp <| by
    change red (_-_)=0
    rw [map_sub,residues,ha,sub_self]
  have scaled {d : ℕ} (H : Poly R (n+2)) (form : H.IsHomogeneous d) (i : Fin s) :
      eval (z i) (centredPointChart a j H)=u i^d*eval (x i) H := by
    have restore : j.insertNth (a j) (fun l ↦ z i l+a (j.succAbove l)) = u i • x i := by
      funext l
      induction l using j.succAboveCases with
      | x => simpa only [Fin.insertNth_apply_same,Pi.smul_apply,smul_eq_mul] using (normalize i).symm
      | p h => simp [z]
    change eval₂Hom (RingHom.id R) _ (centredPointChart a j H)=_
    rw [centredPointChart_eval₂]
    change eval (j.insertNth (a j) (fun l ↦ z i l+a (j.succAbove l))) H=_
    rw [restore,form.eval_smul]
  let f := centredPointChart a j F
  have comparison (q : ℕ) : MvPolynomial.map red f ∈ idealOfVars (Fin (n+1)) (ResidueField R)^q ↔
      pointOrderAtLeast (MvPolynomial.map red F) b q := by
    rw [show f=centredPointChart a j F from rfl,centredPointChart_map,
      show red ∘ a = b from funext ha]
    exact centredPointChart_order_iff _ (hom.map red) b j bj q
  obtain ⟨v,det,lower⟩ := hypersurface_multiplicityDet dim pos f z
    (fun i ↦ (scaled F hom i).trans (by rw [on,mul_zero])) centre
    ((comparison _).mpr order) (fun h ↦ exactOrder ((comparison _).mp h))
    (fun l ↦ centredPointChart a j (p l))
  have eq : (of fun i l ↦ eval (z i) (centredPointChart a j (p l))) =
      of (fun i l ↦ u i^t*(of fun i l ↦ eval (x i) (p l)) i l) := Matrix.ext fun i l ↦ scaled _ (deg l) i
  rw [eq,det_mul_column] at det
  refine ⟨v,((maximalIdeal R^v).unit_mul_mem_iff_mem ?_).mp det,lower⟩
  exact ⟨∏ i, (unit i).unit^t,by simp⟩

theorem projectivePlane_localMultiplicityDet {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {δ s μ t : ℕ} (F : Poly R 3) (hom : F.IsHomogeneous δ)
    (x : Fin s → Vec R 3) (on : ∀ i, eval (x i) F=0) (b : Vec (ResidueField R) 3) (nb : b≠0)
    (repr : ∀ i, ∃ a : ResidueField R, a≠0 ∧ residue R ∘ x i=a • b) (pos : 0<μ)
    (order : pointOrderAtLeast (MvPolynomial.map (residue R) F) b μ)
    (exactOrder : ¬pointOrderAtLeast (MvPolynomial.map (residue R) F) b (μ+1))
    (p : Fin s → Poly R 3) (deg : ∀ l, (p l).IsHomogeneous t) :
    ∃ v : ℕ, (of fun i l ↦ eval (x i) (p l)).det ∈ maximalIdeal R^v ∧ (s:ℝ)^2/(2*μ)-2*s≤v := by
  simpa only [hypersurfaceMultiplicityGain_curve] using projectiveHypersurface_localMultiplicityDet (n:=1) (by decide) F hom x on b nb repr pos order exactOrder p deg

/-- The original integral determinant in one projective residue class.
The lower bound applies over a Dedekind domain and allows any nonzero
prime ideal and any positive residue multiplicity. -/
theorem projectiveHypersurface_multiplicityDet {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k]
    {n δ s μ t : ℕ} (dim : 0<n) (red : R →+* k) (surj : Function.Surjective red) (hp : RingHom.ker red ≠ ⊥)
    (F : Poly R (n+2)) (hom : F.IsHomogeneous δ) (x : Fin s → Vec R (n+2)) (on : ∀ i, eval (x i) F=0)
    (b : Vec k (n+2)) (nb : b≠0) (repr : ∀ i, ∃ a : k, a≠0 ∧ red ∘ x i=a • b) (pos : 0<μ)
    (order : pointOrderAtLeast (MvPolynomial.map red F) b μ)
    (exactOrder : ¬pointOrderAtLeast (MvPolynomial.map red F) b (μ+1))
    (p : Fin s → Poly R (n+2)) (deg : ∀ l, (p l).IsHomogeneous t) :
    ∃ v : ℕ, (of fun i l ↦ eval (x i) (p l)).det ∈ (RingHom.ker red)^v ∧ hypersurfaceMultiplicityGain n s μ≤v := by
  let P := RingHom.ker red
  let _ : P.IsPrime := RingHom.ker_isPrime red
  let S := Localization.AtPrime P
  let ι := algebraMap R S
  let _ : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp
  let _ : IsDiscreteValuationRing S := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp S
  let τ := (algebraMap (R ⧸ P) P.ResidueField).comp (RingHom.quotientKerEquivOfSurjective surj).symm.toRingHom
  have commute (r) : τ (red r)=residue S (ι r) := by
    simp only [τ,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,
      RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  have reduce : MvPolynomial.map (residue S) (MvPolynomial.map ι F) =
      MvPolynomial.map τ (MvPolynomial.map red F) := by
    rw [MvPolynomial.map_map,MvPolynomial.map_map,
      show (residue S).comp ι=τ.comp red from RingHom.ext fun r ↦ (commute r).symm]
  have nonzero : τ ∘ b≠0 := by
    intro zero
    apply nb
    funext l
    exact (map_eq_zero τ).mp (congrFun zero l)
  have rep (i) : ∃ a : ResidueField S, a≠0 ∧ residue S ∘ (ι ∘ x i) = a • (τ ∘ b) := by
    obtain ⟨a,na,eq⟩ := repr i
    refine ⟨τ a,(map_ne_zero τ).mpr na,funext fun l ↦ ?_⟩
    change residue S (ι (x i l))=τ a*τ (b l)
    rw [←commute,←map_mul,show red (x i l)=a*b l from congrFun eq l]
  have compare (m) : pointOrderAtLeast (MvPolynomial.map (residue S) (MvPolynomial.map ι F)) (τ ∘ b) m ↔
      pointOrderAtLeast (MvPolynomial.map red F) b m := by rw [reduce,pointOrderAtLeast_map_iff]
  obtain ⟨v,mem,lower⟩ := projectiveHypersurface_localMultiplicityDet dim (MvPolynomial.map ι F) (hom.map ι)
    (fun i ↦ ι ∘ x i) (fun i ↦ (MvPolynomial.map_eval ι (x i) F).symm.trans (by rw [on,map_zero]))
    (τ ∘ b) nonzero rep pos ((compare _).mpr order) (fun h ↦ exactOrder ((compare _).mp h))
    (fun l ↦ MvPolynomial.map ι (p l)) (fun l ↦ (deg l).map ι)
  refine ⟨v,?_,lower⟩
  change _∈P^v
  rw [←IsLocalization.AtPrime.under_maximalIdeal_pow P S,Ideal.under_def,Ideal.mem_comap,
    (algebraMap R S).map_det]
  have eq : (of fun i l ↦ eval (x i) (p l)).map ι =
      of (fun i l ↦ eval (ι ∘ x i) (MvPolynomial.map ι (p l))) := Matrix.ext fun i l ↦
        MvPolynomial.map_eval ι (x i) (p l)
  change ((of fun i l ↦ eval (x i) (p l)).map ι).det ∈ maximalIdeal S^v
  rwa [eq]

/-- Every original integral evaluation determinant on a single projective
class of curve multiplicity μ has prime-ideal order at least s²/(2μ)−2s.
The prime can be ramified or nonprincipal. -/
theorem projectivePlane_multiplicityDet {R k : Type} [CommRing R] [IsDedekindDomain R] [Field k]
    {δ s μ t : ℕ} (red : R →+* k) (surj : Function.Surjective red) (hp : RingHom.ker red ≠ ⊥)
    (F : Poly R 3) (hom : F.IsHomogeneous δ) (x : Fin s → Vec R 3) (on : ∀ i, eval (x i) F=0)
    (b : Vec k 3) (nb : b≠0) (repr : ∀ i, ∃ a : k, a≠0 ∧ red ∘ x i=a • b) (pos : 0<μ)
    (order : pointOrderAtLeast (MvPolynomial.map red F) b μ)
    (exactOrder : ¬pointOrderAtLeast (MvPolynomial.map red F) b (μ+1))
    (p : Fin s → Poly R 3) (deg : ∀ l, (p l).IsHomogeneous t) :
    ∃ v : ℕ, (of fun i l ↦ eval (x i) (p l)).det ∈ (RingHom.ker red)^v ∧ (s:ℝ)^2/(2*μ)-2*s≤v := by
  simpa only [hypersurfaceMultiplicityGain_curve] using projectiveHypersurface_multiplicityDet (n:=1) (by decide) red surj hp F hom x on b nb repr pos order exactOrder p deg

end DimensionGrowth
