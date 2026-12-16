module

import Conductor
import Mathlib.Tactic.NormNum

-- Quantitative count (current manuscript, §§3–4).
#print axioms Conductor.ScaledModel.equivEquation
#print axioms Conductor.sum_mobiusWeight_ratio
#print axioms Conductor.mobiusTruncatedSum_eq_sum_rowCount
#print axioms Conductor.regularBox_mobius_error
#print axioms Conductor.mobiusTruncation_of_theoremA
#print axioms Conductor.Local.wild_rowCondition_residues
#print axioms Conductor.Local.tameRow_right_congruence
#print axioms Conductor.Local.card_tameRowResidues_eq
#print axioms Conductor.Local.tame_unitScaleInput
#print axioms Conductor.Local.rowCondition_of_scaled_iff
#print axioms Conductor.Local.haarProbability_row_average
#print axioms Conductor.Local.tame_rowResidues
#print axioms Conductor.Local.wild_rowResidues
#print axioms Conductor.periodicRows_finset
#print axioms Conductor.rowCongruences_of_wild
#print axioms Conductor.summable_weighted_rowMass
#print axioms Conductor.realBox_volume_error
#print axioms Conductor.realBox_row_discrepancy
#print axioms Conductor.row_count_error
#print axioms Conductor.mobiusTruncatedSum_isBigO_of_rowCongruences
#print axioms Conductor.conductorAsymptoticWithError_of_truncated_main_term
#print axioms Conductor.conductorAsymptoticWithError_of_rowCongruences
#print axioms Conductor.conductorAsymptoticWithError_of_theoremA_and_formulas

-- Short equations and primitive representatives (v2, §1).
#print axioms Conductor.ShortModel.F_scale
#print axioms Conductor.ShortModel.equationDiscriminant_scale
#print axioms Conductor.ShortModel.exists_primitive_scale
#print axioms Conductor.ShortModel.eq_of_isPrimitive_of_rat_scale
#print axioms Conductor.ShortModel.exists_integral_rat_scale
#print axioms Conductor.ShortModel.existsUnique_primitive_rat_scale
#print axioms Conductor.ShortModel.toCurve_Δ
#print axioms Conductor.ShortModel.toCurve_isElliptic_iff
#print axioms Conductor.ShortModel.rat_scale_of_variableChange
#print axioms Conductor.ShortModel.eq_of_isPrimitive_of_variableChange
#print axioms Conductor.ShortModel.existsUnique_primitive_variableChange
#print axioms Conductor.PrimitiveModel.classOf_bijective
#print axioms Conductor.PrimitiveModel.classOf_bijOn_below
#print axioms Conductor.classCount_eq

-- Reduced ratio, exceptional j-invariants and valuations (v2, §§2–3).
#print axioms Conductor.ratHeight_pos
#print axioms Conductor.ShortModel.content_pos
#print axioms Conductor.ShortModel.content_dvd_numerator
#print axioms Conductor.ShortModel.content_dvd_denominator
#print axioms Conductor.ShortModel.ratio_num
#print axioms Conductor.ShortModel.ratio_den
#print axioms Conductor.ShortModel.ratio_num_natAbs
#print axioms Conductor.ShortModel.ratio_ne_zero
#print axioms Conductor.ShortModel.ratio_ne_one
#print axioms Conductor.ShortModel.height_eq_content_mul_ratHeight
#print axioms Conductor.ShortModel.ratHeight_ratio
#print axioms Conductor.ShortModel.log_ratHeight_ratio
#print axioms Conductor.ShortModel.toCurve_j_div_1728
#print axioms Conductor.ShortModel.toCurve_j_eq_zero_iff
#print axioms Conductor.ShortModel.toCurve_j_eq_1728_iff
#print axioms Conductor.ShortModel.factorization_content
#print axioms Conductor.ShortModel.factorization_content_of_five_le
#print axioms Conductor.ShortModel.factorization_content_le_of_five_le
#print axioms Conductor.ShortModel.factorization_content_le_of_two_or_three
#print axioms Conductor.ShortModel.factorization_eq_of_equal_monomial_factorizations

-- Local minimality, reduction and the difference of discriminants (v2, §§3–4.1).
#print axioms Conductor.ShortModel.padicCurve_Δ
#print axioms Conductor.ShortModel.padicCurve_valuation_Δ
#print axioms Conductor.ShortModel.valuation_scale_lt
#print axioms Conductor.ShortModel.padicCurve_isMinimal_of_five_le
#print axioms Conductor.ShortModel.dvd_B_of_dvd_F_of_dvd_A
#print axioms Conductor.ShortModel.padicCurve_hasGoodReduction_iff
#print axioms Conductor.ShortModel.padicCurve_hasMultiplicativeReduction_iff
#print axioms Conductor.ShortModel.padicCurve_hasAdditiveReduction_iff
#print axioms Conductor.ShortModel.valuation_scale_le_one_of_two_or_three
#print axioms Conductor.ShortModel.valuation_Δ_variableChange
#print axioms Conductor.ShortModel.valuation_Δ_sub_minimal

-- Radical, twist primes and the height-to-conductor estimate (v2, §3).
#print axioms Conductor.ratRadical_pos
#print axioms Conductor.primeFactors_ratRadical
#print axioms Conductor.ratRadical_le
#print axioms Conductor.ShortModel.content_mul_ratio_num
#print axioms Conductor.ShortModel.content_mul_ratio_den
#print axioms Conductor.ShortModel.content_mul_ratio_diff
#print axioms Conductor.ShortModel.dvd_A_or_B_or_F_of_mem_ratioPrimes
#print axioms Conductor.ShortModel.outsideTwistFactor_pos
#print axioms Conductor.ShortModel.outsideTwistFactor_dvd_twistFactor
#print axioms Conductor.ShortModel.twistFactor_dvd_six_mul_radical_mul_outsideTwistFactor
#print axioms Conductor.ShortModel.content_radical_twist_dvd
#print axioms Conductor.ShortModel.coeff_prod_le_height_rpow
#print axioms Conductor.ShortModel.height_rpow_div_le
#print axioms Conductor.PrimitiveModel.axis_factorization_lt_six
#print axioms Conductor.PrimitiveModel.axisRadical_sq_dvd
#print axioms Conductor.PrimitiveModel.exceptional_finite_of_tame

-- Strict cutoff, height tail and the partition by q (v2, §§3–4).
#print axioms Conductor.PrimitiveModel.discriminantRatio_mul
#print axioms Conductor.PrimitiveModel.conductor_pos
#print axioms Conductor.PrimitiveModel.discriminantRatio_pos
#print axioms Conductor.PrimitiveModel.conductor_lt_iff
#print axioms Conductor.PrimitiveModel.pow_dvd_F_of_dvd_ratio_and_conductor
#print axioms Conductor.PrimitiveModel.sq_dvd_F_of_dvd_ratio
#print axioms Conductor.PrimitiveModel.finite_heightBox
#print axioms Conductor.PrimitiveModel.finite_inBox
#print axioms Conductor.PrimitiveModel.finite_below_of_finite_high
#print axioms Conductor.PrimitiveModel.fiber_zero
#print axioms Conductor.PrimitiveModel.count_partition
#print axioms Conductor.PrimitiveModel.regularWeight_finite_and_ncard_mul_le
#print axioms Conductor.PrimitiveModel.regularTail_finite_and_ncard_le
#print axioms Conductor.PrimitiveModel.regularRatioTail_finite_and_ncard_le
#print axioms Conductor.PrimitiveModel.high_finite_and_ncard_le
#print axioms Conductor.PrimitiveModel.high_estimates_of_moment
#print axioms Conductor.moment_parameters
#print axioms Conductor.high_tail_exponent_gap
#print axioms Conductor.tendsto_div_mainScale_of_isBigO
#print axioms Conductor.tendsto_high_div_mainScale

-- Summation and the hypotheses of the final implication (v2, §4.3).
#print axioms Conductor.tendsto_normalized_count
#print axioms Conductor.mainConstant_pos
#print axioms Conductor.sum_fixed_masses
#print axioms Conductor.asymptotic_of_estimates

-- The local exponent, the global product and v2, §4.1, including 2 and 3.
#print axioms Conductor.Local.auxPrime_spec
#print axioms Conductor.Local.IsSwan.unique
#print axioms Conductor.Local.HasExponent.unique
#print axioms Conductor.Local.conductorBound_two
#print axioms Conductor.Local.conductorBound_three
#print axioms Conductor.Local.conductorBound_of_five_le
#print axioms Conductor.Local.minimal_reduction_iff
#print axioms Conductor.Local.hasExponent_of_swan
#print axioms Conductor.Local.exponent_spec
#print axioms Conductor.PrimitiveModel.localIndex_eq
#print axioms Conductor.PrimitiveModel.localIndex_spec
#print axioms Conductor.PrimitiveModel.localIndex_tame
#print axioms Conductor.PrimitiveModel.localIndex_le
#print axioms Conductor.PrimitiveModel.conductorProduct_ne_zero
#print axioms Conductor.PrimitiveModel.factorization_conductorProduct
#print axioms Conductor.conductor_classOf
#print axioms Conductor.conductor_factorization
#print axioms Conductor.conductor_dvd
#print axioms Conductor.prime_dvd_conductor
#print axioms Conductor.sq_dvd_conductor
#print axioms Conductor.ratio_factorization
#print axioms Conductor.Local.curve_delta
#print axioms Conductor.Local.valuation_le_of_mem_stratum
#print axioms Conductor.Local.stratum_congruence
#print axioms Conductor.Local.stratum_residues
#print axioms Conductor.Local.stratum_clopen
#print axioms Conductor.Local.disc_ofModel
#print axioms Conductor.Local.curve_ofModel
#print axioms Conductor.Local.ofModel_mem_stratum_iff
#print axioms Conductor.Local.ratio_eq_iff_strata
#print axioms Conductor.Local.measurableSet_stratum
#print axioms Conductor.conductorAsymptotic_of_estimates

-- Local masses, congruence covers, finite CRT and v2's real volume.
#print axioms Conductor.ShortModel.valuation_le_iff_padic_valuation_ge
#print axioms Conductor.Local.exponent_le_disc
#print axioms Conductor.Local.iUnion_stratum
#print axioms Conductor.Local.pairwise_disjoint_stratum
#print axioms Conductor.Local.open_reduction_fiber
#print axioms Conductor.Local.haarProbability_disc_zero
#print axioms Conductor.Local.haarProbability_nonprimitive
#print axioms Conductor.Local.haarProbability_primitive
#print axioms Conductor.Local.hasSum_haarProbability_stratum
#print axioms Conductor.Local.haarProbability_residues
#print axioms Conductor.Local.density_eq_residue_proportion
#print axioms Conductor.hasSum_localDensity
#print axioms Conductor.mem_combineResidues_int
#print axioms Conductor.card_combineResidues
#print axioms Conductor.proportion_combineResidues
#print axioms Conductor.exists_combined_residues
#print axioms Conductor.finite_strata_residues
#print axioms Conductor.unit_square_eq_or_eq_neg
#print axioms Conductor.dyadic_square_eq_or_eq_neg
#print axioms Conductor.mem_tameUnitResidues
#print axioms Conductor.card_tameUnitResidues
#print axioms Conductor.card_pair_lifts_le
#print axioms Conductor.card_pair_preimage_le
#print axioms Conductor.card_tameUnitCover
#print axioms Conductor.card_discriminantResidues_sq
#print axioms Conductor.PrimitiveModel.pow_dvd_F_of_prime_pow_dvd_ratio
#print axioms Conductor.PrimitiveModel.sq_dvd_F_of_not_primitiveAt
#print axioms Conductor.PrimitiveModel.mem_discriminantResidues_of_prime_dvd_ratio
#print axioms Conductor.PrimitiveModel.tame_cover_divisibility
#print axioms Conductor.PrimitiveModel.additive_cancellation_valuations
#print axioms Conductor.PrimitiveModel.additive_separate_valuations
#print axioms Conductor.PrimitiveModel.mem_tameUnitCover_of_prime_pow_dvd_ratio
#print axioms Conductor.isOpen_realRegion
#print axioms Conductor.realRegion_volume_lt_top
#print axioms Conductor.realVolume_pos
#print axioms Conductor.volume_realDiscriminantRegion
#print axioms Conductor.realVolume_discriminantRegion

-- Uniform covers, Euler masses and the remaining counting estimates.
#print axioms Conductor.Local.residue_mono
#print axioms Conductor.Local.primitiveAt_iff
#print axioms Conductor.PrimitiveModel.axisCoefficient_nonzero
#print axioms Conductor.conductorAsymptotic_of_countingEstimates
#print axioms Conductor.hasSum_fixedDensity
#print axioms Conductor.PrimitiveModel.exceptional_isBigO_of_tame
#print axioms Conductor.PrimitiveModel.exceptional_conductor_isBigO
#print axioms Conductor.localDensity_nonneg
#print axioms Conductor.weightedDensity_nonneg
#print axioms Conductor.density_le_weightedDensity
#print axioms Conductor.weightedDensity_le_cover
#print axioms Conductor.summable_weightedDensity
#print axioms Conductor.multipliable_localDensity_zero
#print axioms Conductor.multipliable_localDensity_factorization
#print axioms Conductor.densityProduct_hasProd_pos
#print axioms Conductor.Local.exists_primitiveModel_residue
#print axioms Conductor.Local.stratum_subset_primeCover
#print axioms Conductor.localDensity_le_primeCoverMass
#print axioms Conductor.card_lifts_le
#print axioms Conductor.exists_divisible_pair_cover
#print axioms Conductor.exists_scaled_square_cover
#print axioms Conductor.PrimitiveModel.exists_tame_cover
#print axioms Conductor.PrimitiveModel.wild_large_valuations
#print axioms Conductor.PrimitiveModel.exists_wild_cover
#print axioms Conductor.weightedCover_nonneg
#print axioms Conductor.summable_weighted_prime
#print axioms Conductor.coverTail_nonneg
#print axioms Conductor.summable_coverTail
#print axioms Conductor.summable_weighted_coverMass
#print axioms Conductor.exists_prime_cover
#print axioms Conductor.primeCoverMass_nonneg
#print axioms Conductor.primeCoverMass_zero
#print axioms Conductor.primeCoverMass_le
#print axioms Conductor.coverFactor_zero
#print axioms Conductor.coverMass_one
#print axioms Conductor.coverMass_nonneg
#print axioms Conductor.coverMass_prime_pow
#print axioms Conductor.coverMass_mul
#print axioms Conductor.exists_uniform_cover

-- Diagonal charts, spacing, the rational series and the twist moment (v2 §§2–3).
#print axioms Conductor.PrimitiveModel.exists_six_pow_card_primeFactors_le
#print axioms Conductor.Diagonal.normalJacobian_det
#print axioms Conductor.Diagonal.boundary_pullback
#print axioms Conductor.Diagonal.diagonal_ideal_first
#print axioms Conductor.Diagonal.diagonal_ideal_second
#print axioms Conductor.Diagonal.minor_ne_zero
#print axioms Conductor.Diagonal.totalContent_pos
#print axioms Conductor.Diagonal.markedContent_dvd_total
#print axioms Conductor.Diagonal.normFactor_eq
#print axioms Conductor.Diagonal.totalNorm_eq
#print axioms Conductor.Diagonal.markedNorm_lower
#print axioms Conductor.Diagonal.exceptionalHeight_lower
#print axioms Conductor.Diagonal.meetsMark_iff
#print axioms Conductor.Diagonal.ChartComparison.contact_subset
#print axioms Conductor.Diagonal.primeSum_union_le
#print axioms Conductor.Diagonal.primeSum_ratioPrimes
#print axioms Conductor.Diagonal.primeSum_contactPrimes_le
#print axioms Conductor.Diagonal.ChartComparison.avoid
#print axioms Conductor.Diagonal.diagonalBound_of_truncated
#print axioms Conductor.Diagonal.one_le_alpha
#print axioms Conductor.Diagonal.one_le_height_mul
#print axioms Conductor.Diagonal.log_weight_le
#print axioms Conductor.Diagonal.concave_gap
#print axioms Conductor.Diagonal.rescaled_gap
#print axioms Conductor.Diagonal.separation_of_diagonalBound
#print axioms Conductor.Diagonal.grid_card_le
#print axioms Conductor.Diagonal.packed_card_le
#print axioms Conductor.Diagonal.chart_spacing
#print axioms Conductor.Diagonal.chart_spacing_of_truncated
#print axioms Conductor.Diagonal.tripleHeight_le
#print axioms Conductor.Diagonal.invariants_sub
#print axioms Conductor.Diagonal.invariants_inv
#print axioms Conductor.Diagonal.spacing_of_truncated
#print axioms Conductor.Diagonal.seriesWeight_nonneg
#print axioms Conductor.Diagonal.mem_admissible_iff
#print axioms Conductor.Diagonal.seriesWeight_le
#print axioms Conductor.Diagonal.series_of_spacing
#print axioms Conductor.Diagonal.series_of_truncated
#print axioms Conductor.PrimitiveModel.eq_of_ratio_twists_sign
#print axioms Conductor.PrimitiveModel.twistKey_card_le
#print axioms Conductor.PrimitiveModel.twist_multiplicity
#print axioms Conductor.PrimitiveModel.productWeight_nonneg
#print axioms Conductor.PrimitiveModel.regularWeight_le_product
#print axioms Conductor.PrimitiveModel.moment_of_series
#print axioms Conductor.PrimitiveModel.moment_of_truncated

-- Norm fibres, the lattice estimate and the remaining assumptions (v2 §§4.2–4.3).
#print axioms Conductor.NormFiber.norm_identity
#print axioms Conductor.NormFiber.unique_in_bin
#print axioms Conductor.NormFiber.exists_root
#print axioms Conductor.NormFiber.positiveSolutions_bound
#print axioms Conductor.finite_residueBox
#print axioms Conductor.realBox_volume_le
#print axioms Conductor.fiber_le_of_discrepancy
#print axioms Conductor.majorant_of_discrepancy
#print axioms Conductor.moment_at_99_97
#print axioms Conductor.conductorAsymptotic_of_truncated_and_box

-- Uniform lattice estimates, large prime squares and assembly in the height box.
#print axioms Conductor.Lattice.finite_grid_preimage
#print axioms Conductor.Lattice.interval_discrepancy
#print axioms Conductor.Lattice.finite_pairGrid
#print axioms Conductor.Lattice.plane_discrepancy
#print axioms Conductor.finite_shortHeightBox
#print axioms Conductor.latticeDiscrepancy_48
#print axioms Conductor.measurableSet_realBox
#print axioms Conductor.volume_realBox_scale
#print axioms Conductor.realVolume_realBox_scale
#print axioms Conductor.tendsto_realVolume_realBox
#print axioms Conductor.tendsto_boxArea_normalized
#print axioms Conductor.tendsto_residueBox_normalized
#print axioms Conductor.finite_integerBox
#print axioms Conductor.finite_finiteSieve
#print axioms Conductor.tendsto_finiteSieve_normalized
#print axioms Conductor.finiteSieve_diff_subset_squareTail
#print axioms Conductor.fixed_of_squareTail
#print axioms Conductor.ncard_le_sum_of_cover
#print axioms Conductor.exists_divisor_in_window
#print axioms Conductor.boundedDivisor_le
#print axioms Conductor.windowRatio_isBigO
#print axioms Conductor.square_at_prime_le
#print axioms Conductor.inverseSquares_sum
#print axioms Conductor.squareTail_of_largePrimeSquare
#print axioms Conductor.largeRatio_of_largePrimeSquare
#print axioms Conductor.shortHeight_terms
#print axioms Conductor.shortHeight_F
#print axioms Conductor.shortHeight_bounds
#print axioms Conductor.mem_integerInterval
#print axioms Conductor.mem_integerInterval_of_abs_le
#print axioms Conductor.card_integerInterval_le
#print axioms Conductor.squareParam_power
#print axioms Conductor.divisors_card_le_prod
#print axioms Conductor.divisor_subpower
#print axioms Conductor.logBins_subpower
#print axioms Conductor.NormFiber.roots_prime_pow
#print axioms Conductor.NormFiber.roots_mul_le
#print axioms Conductor.NormFiber.roots_bound
#print axioms Conductor.NormFiber.normSolutions_subpower
#print axioms Conductor.midPrimeSquare_bound
#print axioms Conductor.farPrimeSquare_bound
#print axioms Conductor.largePrimeSquare_isBigO
#print axioms Conductor.largePrimeSquare_estimate
#print axioms Conductor.Diagonal.gcd_padded
#print axioms Conductor.Diagonal.sup_padded
#print axioms Conductor.verifiedBoxEstimates
#print axioms Conductor.conductorAsymptotic_of_truncated

-- ProjectiveClosure
#print axioms Conductor.Diagonal.exists_openTuple_eval_ne_zero
#print axioms Conductor.Diagonal.Parametrization.point_mem_iff
#print axioms Conductor.Diagonal.Parametrization.equations_prime
#print axioms Conductor.Diagonal.Parametrization.closed
#print axioms Conductor.Diagonal.Parametrization.eval_subst
#print axioms Conductor.Diagonal.Parametrization.point_mem_locus
#print axioms Conductor.Diagonal.Parametrization.basic
#print axioms Conductor.Diagonal.Parametrization.principal
#print axioms Conductor.Diagonal.Parametrization.dense

-- IntegralHeight
#print axioms Conductor.Diagonal.gcd_natAbs_cast
#print axioms Conductor.Diagonal.exists_primitive_vector
#print axioms Conductor.Diagonal.mulHeight_integral
#print axioms Conductor.Diagonal.logHeight_integral

-- SectionHeight
#print axioms Conductor.Diagonal.ratHeight_eq_den_normFactor
#print axioms Conductor.Diagonal.clear_sections
#print axioms Conductor.Diagonal.section_sup
#print axioms Conductor.Diagonal.section_logHeight

-- GraphSections
#print axioms Conductor.Diagonal.Graph.firstHeight_eq
#print axioms Conductor.Diagonal.Graph.minorHeight_eq

-- GraphModel
#print axioms Conductor.Diagonal.Graph.value_eq
#print axioms Conductor.Diagonal.Graph.equations_prime
#print axioms Conductor.Diagonal.Graph.closed
#print axioms Conductor.Diagonal.Graph.frame_vector
#print axioms Conductor.Diagonal.Graph.value_ne_zero
#print axioms Conductor.Diagonal.Graph.lift_point
#print axioms Conductor.Diagonal.Graph.dense
#print axioms Conductor.Diagonal.Graph.principal

-- GraphBoundary
#print axioms Conductor.Diagonal.Graph.cubic_homogeneous
#print axioms Conductor.Diagonal.Graph.boundary_closed
#print axioms Conductor.Diagonal.Graph.point_boundary_iff
#print axioms Conductor.Diagonal.Graph.slice_segre
#print axioms Conductor.Diagonal.Graph.marked_segre_iff
#print axioms Conductor.Diagonal.Graph.rational_boundary_iff
#print axioms Conductor.Diagonal.Graph.lift_off_boundary
#print axioms Conductor.Diagonal.Graph.reduced_marked_iff
#print axioms Conductor.Diagonal.Graph.contact_iff

-- GraphReduction
#print axioms Conductor.Diagonal.Graph.primitiveRep_exists
#print axioms Conductor.Diagonal.Graph.PrimitiveRep.modP_ne_zero
#print axioms Conductor.Diagonal.Graph.eval_scale
#print axioms Conductor.Diagonal.Graph.reduced_equation
#print axioms Conductor.Diagonal.Graph.reduced_ratio
#print axioms Conductor.Diagonal.Graph.reduction_marked_iff

-- GraphComparison
#print axioms Conductor.Diagonal.Graph.data_contact
#print axioms Conductor.Diagonal.Graph.baseHeight_lift
#print axioms Conductor.Diagonal.Graph.canonicalHeight_lift
#print axioms Conductor.Diagonal.Graph.boundaryHeight_lift
#print axioms Conductor.Diagonal.Graph.comparison
#print axioms Conductor.Diagonal.Graph.diagonalBound

-- GraphScheme
#print axioms Conductor.Diagonal.Graph.projection_proper
#print axioms Conductor.Diagonal.Graph.vanish_reduced
#print axioms Conductor.Diagonal.Graph.closedImmersion
#print axioms Conductor.Diagonal.Graph.proper
#print axioms Conductor.Diagonal.Graph.reduced_scheme
#print axioms Conductor.Diagonal.Graph.boundary_reduced
#print axioms Conductor.Diagonal.Graph.boundary_embedding
#print axioms Conductor.Diagonal.Graph.boundary_range
#print axioms Conductor.Diagonal.Graph.schemeComparison
#print axioms Conductor.Diagonal.Graph.irreducible
#print axioms Conductor.Diagonal.Graph.integral

-- GraphChart
#print axioms Conductor.Diagonal.Graph.Pivot.e_i
#print axioms Conductor.Diagonal.Graph.Pivot.e_j
#print axioms Conductor.Diagonal.Graph.Pivot.down_sub_one
#print axioms Conductor.Diagonal.Graph.Pivot.down_sub
#print axioms Conductor.Diagonal.Graph.Pivot.affine_down
#print axioms Conductor.Diagonal.Graph.Pivot.chart_key
#print axioms Conductor.Diagonal.Graph.Pivot.chart_pivot
#print axioms Conductor.Diagonal.Graph.Pivot.chart_z
#print axioms Conductor.Diagonal.Graph.Pivot.chart_r
#print axioms Conductor.Diagonal.Graph.Pivot.chart_e
#print axioms Conductor.Diagonal.Graph.Pivot.recover_chart
#print axioms Conductor.Diagonal.Graph.Pivot.down_inverse

-- ChartRing
#print axioms Conductor.Diagonal.Parametrization.equations_ext
#print axioms Conductor.Diagonal.Parametrization.chart_kernel
#print axioms Conductor.Diagonal.Graph.Pivot.value_coordinates
#print axioms Conductor.Diagonal.Graph.Pivot.coordinates_surjective
#print axioms Conductor.Diagonal.Graph.Pivot.same_equations
#print axioms Conductor.Diagonal.Graph.Pivot.chartIdeal_eq
#print axioms Conductor.Diagonal.Graph.Pivot.chartEquiv

-- ChartJacobian
#print axioms Conductor.Diagonal.Graph.Pivot.total_boundary
#print axioms Conductor.Diagonal.Graph.Pivot.residual_of_r_zero
#print axioms Conductor.Diagonal.Graph.Pivot.boundary_of_r_zero
#print axioms Conductor.Diagonal.Graph.Pivot.boundary_support
#print axioms Conductor.Diagonal.Graph.Pivot.jacobian_det
#print axioms Conductor.Diagonal.Graph.Pivot.log_identity
#print axioms Conductor.Diagonal.Graph.Pivot.boundary_factorization
#print axioms Conductor.Diagonal.Graph.Pivot.oneFactors_at_zero
#print axioms Conductor.Diagonal.Graph.Pivot.zeroFactors_at_one
#print axioms Conductor.Diagonal.Graph.Pivot.inverseBoundaryParameters_apply
#print axioms Conductor.Diagonal.Graph.Pivot.boundaryParameters_inverse

-- ProjectiveChart
#print axioms Conductor.Diagonal.Parametrization.fractionEval_mk
#print axioms Conductor.Diagonal.Parametrization.chartEval_mk
#print axioms Conductor.Diagonal.Parametrization.chartEval_surjective
#print axioms Conductor.Diagonal.Parametrization.fraction_mem_chartPrime
#print axioms Conductor.Diagonal.Parametrization.chartPrime_iff

-- GraphAffineChart
#print axioms Conductor.Diagonal.Graph.Pivot.sectionEval_surjective
#print axioms Conductor.Diagonal.Graph.Pivot.sectionIso_fromSpec
#print axioms Conductor.Diagonal.Graph.Pivot.section_support_iff
#print axioms Conductor.Diagonal.Graph.Pivot.chart_sheafIdeal
#print axioms Conductor.Diagonal.Graph.Pivot.affineChart_over
#print axioms Conductor.Diagonal.Graph.Pivot.smooth_affineChart
#print axioms Conductor.Diagonal.Graph.Pivot.exists_openChart_lift

-- Projective frames and the full chart cover
#print axioms Conductor.Diagonal.Parametrization.exists_pivot
#print axioms Conductor.Diagonal.Parametrization.coordinatesAt_identity
#print axioms Conductor.Diagonal.Graph.coordinatesAt_factor
#print axioms Conductor.Diagonal.Graph.factorAt_identity
#print axioms Conductor.Diagonal.Graph.directionsAt_proportional
#print axioms Conductor.Diagonal.Graph.exists_raw_pivot
#print axioms Conductor.Diagonal.Graph.exists_common_pivot_of_diagonal
#print axioms Conductor.Diagonal.Graph.reciprocal_preserves_equations
#print axioms Conductor.Diagonal.Graph.Pivot.exists_reciprocal_chart_of_infinity_diagonal
#print axioms Conductor.Diagonal.Graph.exists_chart_pivot
#print axioms Conductor.Diagonal.Parametrization.functionChartPrime_iff
#print axioms Conductor.Diagonal.Graph.mixed_equations
#print axioms Conductor.Diagonal.Graph.mixedBaseEquiv
#print axioms Conductor.Diagonal.Graph.pivotChartIso_ambient
#print axioms Conductor.Diagonal.Graph.mixedOpen_smooth
#print axioms Conductor.Diagonal.Graph.mem_mixedOpen
#print axioms Conductor.Diagonal.Graph.schemeChart_cover
#print axioms Conductor.Diagonal.Graph.smooth_toSpec

-- Reduced equations, canonical forms, projective transitions and section ratios
#print axioms Conductor.Diagonal.TriangularBoundary.squarefree
#print axioms Conductor.Diagonal.TriangularBoundary.radical
#print axioms Conductor.Diagonal.TriangularBoundary.crossings
#print axioms Conductor.Diagonal.TriangularBoundary.local_equation
#print axioms Conductor.Diagonal.Graph.Pivot.chartBoundary_equation
#print axioms Conductor.Diagonal.Graph.chartRows_crossings
#print axioms Conductor.Diagonal.Graph.pivot_boundary_iff
#print axioms Conductor.Diagonal.Graph.Pivot.boundary_iff
#print axioms Conductor.Diagonal.Graph.Pivot.reciprocal_boundary_iff
#print axioms Conductor.Diagonal.Graph.mixed_boundary_iff
#print axioms Conductor.Diagonal.Graph.chartMap_open
#print axioms Conductor.Diagonal.Graph.chartMap_range
#print axioms Conductor.Diagonal.Graph.chartMap_boundary
#print axioms Conductor.Diagonal.Graph.boundary_hasCrossingCharts
#print axioms Conductor.Diagonal.Graph.Pivot.finite_differential
#print axioms Conductor.Diagonal.Graph.mixedFrame_equations
#print axioms Conductor.Diagonal.Graph.chart_divisor_equations
#print axioms Conductor.Diagonal.Graph.chartPull_ambient
#print axioms Conductor.Diagonal.Graph.chartPull_base
#print axioms Conductor.Diagonal.Graph.chartPull_embedding
#print axioms Conductor.Diagonal.Graph.chartEmbedding_coordinate
#print axioms Conductor.Diagonal.Graph.chartEmbedding_injective
#print axioms Conductor.Diagonal.Graph.chartFactor_ratio
#print axioms Conductor.Diagonal.Graph.chartValue_marks
#print axioms Conductor.Diagonal.Graph.chartValue_lines
#print axioms Conductor.Diagonal.Graph.chartValue_minor
#print axioms Conductor.Diagonal.Graph.projective_heights
#print axioms Conductor.Diagonal.Graph.canonical_presentation
#print axioms Conductor.Diagonal.Graph.boundary_presentation
#print axioms Conductor.Diagonal.Graph.overlap_pivotRatio
#print axioms Conductor.Diagonal.Graph.factorRatio_unit
#print axioms Conductor.Diagonal.Graph.ProjectiveWeight.transition_value
#print axioms Conductor.Diagonal.Graph.ProjectiveWeight.transition_cocycle
#print axioms Conductor.Diagonal.Graph.genericX_ratio
#print axioms Conductor.Diagonal.Graph.baseSection_regular
#print axioms Conductor.Diagonal.Graph.genericX_independent
#print axioms Conductor.Diagonal.Graph.genericX_generates
#print axioms Conductor.Diagonal.Graph.chartEmbedding_generates
#print axioms Conductor.Diagonal.Graph.base_big_by_ratios

-- Log canonical height and the rational-point truncation
#print axioms Conductor.Diagonal.Graph.log_presentation
#print axioms Conductor.Diagonal.Graph.logWeight_formula
#print axioms Conductor.Diagonal.Graph.log_height
#print axioms Conductor.Diagonal.Graph.contact_set_iff
#print axioms Conductor.Diagonal.Graph.projectiveTruncation_iff

-- The dimension, exponents and truncation parameter used in v2 §2.
section
open Conductor.Diagonal Conductor.Diagonal.Graph

example : HasCrossingCharts (W := scheme 100) (Set.range (boundaryIdeal 100).subschemeι) 100 :=
  boundary_hasCrossingCharts 100

example : BigByRatios 100 baseWeight := base_big_by_ratios 100

example : Presents (logWeight 100) (volumeCoefficient * reducedCoefficient) (genericMarks 100) :=
  log_presentation (by decide)

example : logWeight 100 = ⟨-195,98,-98⟩ := by
  rw [logWeight_formula (by decide)]
  rfl

example : ProjectiveTruncation 100 (1/10^4) ↔
    TruncatedInequality (schemeData 100) (1/10^4) := projectiveTruncation_iff (by decide) _

end

-- GraphPointHeight
#print axioms Conductor.Diagonal.Graph.Rational.toMorphism_ambient
#print axioms Conductor.Diagonal.Graph.Rational.pivotMap_ambient
#print axioms Conductor.Diagonal.Graph.Rational.pivotMap_eval
#print axioms Conductor.Diagonal.Graph.Rational.factorFromPivot_eq
#print axioms Conductor.Diagonal.Graph.Rational.projectiveFactorFromPivot_eq
#print axioms Conductor.Diagonal.Graph.Rational.projectiveFactorHeight
#print axioms Conductor.Diagonal.Graph.Rational.baseFactorHeight
#print axioms Conductor.Diagonal.Graph.ProjectiveWeight.height_fromPivot

-- GraphIntegralModel
#print axioms Conductor.Diagonal.Graph.integral_eval_zero
#print axioms Conductor.Diagonal.Graph.integral_proper
#print axioms Conductor.Diagonal.Graph.PrimitiveRep.integralAmbientSection_mem_homogeneous
#print axioms Conductor.Diagonal.Graph.Rational.integralSection_over

-- GraphIntegralContact
#print axioms Conductor.Diagonal.Graph.integralIdeal_extension
#print axioms Conductor.Diagonal.Graph.ambientGeneric_support
#print axioms Conductor.Diagonal.Graph.Rational.section_generic
#print axioms Conductor.Diagonal.Graph.contact_on_integralScheme

-- GraphIntegralCharts
#print axioms Conductor.Diagonal.Graph.chartCoefficientMap_localization
#print axioms Conductor.Diagonal.Graph.ambientGeneric_pullback

-- GraphGenericFiber
#print axioms Conductor.Diagonal.Graph.genericEmbedding_pullback
#print axioms Conductor.Diagonal.Graph.genericFiber_pullback
#print axioms Conductor.Diagonal.Graph.genericBoundary_pullback
#print axioms Conductor.Diagonal.Graph.Rational.integralSection_generic
#print axioms Conductor.Diagonal.Graph.Rational.integralSection_unique
#print axioms Conductor.Diagonal.Graph.boundaryIdeal_chart
#print axioms Conductor.Diagonal.Graph.boundaryIdeal_chartTop
#print axioms Conductor.Diagonal.Graph.chartBoundarySection_regular

-- GraphSchemeTruncation
#print axioms Conductor.Diagonal.Graph.ProjectiveWeight.evaluatedHeight_eq
#print axioms Conductor.Diagonal.Graph.integralContact_iff
#print axioms Conductor.Diagonal.Graph.integralTruncation_iff

-- Étale boundary coordinates and the canonical differential form.
#print axioms Conductor.Diagonal.coordinateMap_etale
#print axioms Conductor.Diagonal.HasCrossingCharts.hasEtaleCrossingCharts
#print axioms Conductor.Diagonal.Graph.boundary_hasEtaleCrossingCharts
#print axioms Conductor.Diagonal.Graph.chartValue_fraction
#print axioms Conductor.Diagonal.Graph.chartDifferentialBasis_repr
#print axioms Conductor.Diagonal.Graph.chartDifferentialBasis_repr_genericX
#print axioms Conductor.Diagonal.Graph.regularDifferentialBasis_apply
#print axioms Conductor.Diagonal.Graph.chartDifferentialBasis_fromRegular
#print axioms Conductor.Diagonal.Graph.chartVolumeCoordinate_basis
#print axioms Conductor.Diagonal.Graph.chartVolumeCoordinate_genericVolume
#print axioms Conductor.Diagonal.Graph.genericVolume_eq_smul_chartBasis
#print axioms Conductor.Diagonal.Graph.canonical_differential_presentation
#print axioms Conductor.Diagonal.Graph.log_differential_presentation
#print axioms Conductor.Diagonal.Graph.chartBasis_transition
#print axioms Conductor.Diagonal.Graph.canonical_transition

-- Cartier presentations, heights and the rational-point case of Theorem A.
#print axioms Conductor.Diagonal.Parametrization.functionChartEval_glues
#print axioms Conductor.Diagonal.Graph.chartEmbedding_glues
#print axioms Conductor.Diagonal.CartierAtlas.generic_dominant
#print axioms Conductor.Diagonal.CartierAtlas.genericOverlap_injective
#print axioms Conductor.Diagonal.CartierAtlas.overlap_identity
#print axioms Conductor.Diagonal.CartierAtlas.lift_exists
#print axioms Conductor.Diagonal.CartierAtlas.System.entry_pivot
#print axioms Conductor.Diagonal.CartierAtlas.System.compatible
#print axioms Conductor.Diagonal.CartierAtlas.System.changeFrame_cocycle
#print axioms Conductor.Diagonal.CartierAtlas.System.changeFrame_pull
#print axioms Conductor.Diagonal.CartierAtlas.System.vector_change
#print axioms Conductor.Diagonal.CartierAtlas.System.point_eq
#print axioms Conductor.Diagonal.CartierAtlas.System.height_eq
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.frame_ne
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.transition_cocycle
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.transition_pull
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.transition_generic
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.section_glues
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.height_on_chart
#print axioms Conductor.Diagonal.CartierAtlas.System.segre_generator
#print axioms Conductor.Diagonal.CartierAtlas.System.segre_height
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.positivePart_frame
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.positivePart_height
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.difference_frame
#print axioms Conductor.Diagonal.CartierAtlas.Difference.transition_cocycle
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.positivePart_transition
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.difference_transition
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.difference_section
#print axioms Conductor.Diagonal.CartierAtlas.Presentation.difference_height
#print axioms Conductor.Diagonal.Graph.chartEmbedding_fractions
#print axioms Conductor.Diagonal.Graph.ProjectiveWeight.bundle_frame
#print axioms Conductor.Diagonal.Graph.ProjectiveWeight.bundle_regular
#print axioms Conductor.Diagonal.Graph.base_bundle_big
#print axioms Conductor.Diagonal.Graph.Rational.chart_key
#print axioms Conductor.Diagonal.Graph.Rational.chart_pivotMap
#print axioms Conductor.Diagonal.Graph.Rational.chart_factor
#print axioms Conductor.Diagonal.Graph.ProjectiveWeight.bundle_height
#print axioms Conductor.Diagonal.Graph.atlas_volume
#print axioms Conductor.Diagonal.Graph.atlas_equation
#print axioms Conductor.Diagonal.Graph.log_generator
#print axioms Conductor.Diagonal.Graph.log_bundle_isLogCanonical
#print axioms Conductor.Diagonal.OpenAITheoremA
#print axioms Conductor.Diagonal.Graph.vojtaModel
#print axioms Conductor.Diagonal.Graph.vojtaPair
#print axioms Conductor.Diagonal.Graph.log_difference_isLogCanonical
#print axioms Conductor.Diagonal.Graph.base_difference_big
#print axioms Conductor.Diagonal.Graph.ProjectiveWeight.difference_height
#print axioms Conductor.Diagonal.Graph.vojta_inequality
#print axioms Conductor.Diagonal.Graph.integralTruncation_of_theoremA
#print axioms Conductor.Diagonal.Graph.truncated_of_theoremA
#print axioms Conductor.Diagonal.Graph.truncated100_of_theoremA

-- GraphRationalPoint
#print axioms Conductor.Diagonal.Graph.eval_normalized
#print axioms Conductor.Diagonal.Graph.Rational.ambientMap_apply
#print axioms Conductor.Diagonal.Graph.Rational.ker_le
#print axioms Conductor.Diagonal.Graph.Rational.toMorphism_apply
#print axioms Conductor.Diagonal.Graph.Rational.toMorphism_over

-- SmallTorsion
#print axioms Conductor.Local.three_torsion_root
#print axioms Conductor.Local.torsion_abscissas
#print axioms Conductor.Local.torsion_cover

-- DivisionField
#print axioms Conductor.Local.torsionCoordinates_finite
#print axioms Conductor.Local.divisionField_finite
#print axioms Conductor.Local.divisionField_galois
#print axioms Conductor.Local.lowerGroup_pos
#print axioms Conductor.Local.fixedTorsion_size
#print axioms Conductor.Local.fixedTorsion_log

-- TorsionRoots
#print axioms Conductor.Local.division_separable
#print axioms Conductor.Local.three_torsion_of_root
#print axioms Conductor.Local.many_abscissas

-- LowerGroups
#print axioms Conductor.Local.lowerGroup_refl
#print axioms Conductor.Local.lowerGroup_antitone
#print axioms Conductor.Local.lowerGroup_separated
#print axioms Conductor.Local.lowerGroup_eventually

-- SwanSum
#print axioms Conductor.Local.torsion_descends
#print axioms Conductor.Local.fixedTorsion_full
#print axioms Conductor.Local.swanTerm_eventually_zero
#print axioms Conductor.Local.swanNumerator_stable
#print axioms Conductor.Local.isSwan_iff
#print axioms Conductor.Local.swanExists_iff_dvd

-- ConductorFormulas
#print axioms Conductor.Local.swan_integral_of_ogg
#print axioms Conductor.Local.exponent_le_scaled
#print axioms Conductor.Local.arithmeticInput_of_formulas

-- GlobalReduction
#print axioms Conductor.conductorAsymptotic_of_graph
#print axioms Conductor.conductorAsymptotic_of_graph_and_formulas
#print axioms Conductor.conductorAsymptotic_of_projective_and_formulas
#print axioms Conductor.conductorAsymptotic_of_integral_and_formulas
#print axioms Conductor.conductorAsymptotic_of_theoremA_and_formulas
#print axioms Conductor.graph_spacing_of_theoremA
#print axioms Conductor.rational_series_of_theoremA
#print axioms Conductor.height_moment_of_theoremA
#print axioms Conductor.regularRatioTail_of_theoremA

-- Two primitive short equations which are nonminimal at a small prime.
-- In each example the exponent on the minimal equation must be zero.
section
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open Conductor Conductor.Local

private theorem test_good_change {p : ℕ} [Fact p.Prime] (h : ArithmeticInput p)
    (W : WeierstrassCurve ℚ_[p]) (C : VariableChange ℚ_[p]) (z : ℤ)
    (hz : ¬ (p : ℤ) ∣ z) (hi : (C • W).IsIntegral ℤ_[p]) (hd : (C • W).Δ = z) :
    exponent p h W = 0 := by
  have hv : (maximalIdeal ℤ_[p]).valuation ℚ_[p] (C • W).Δ = 1 := by
    rw [hd, ← map_intCast (algebraMap ℤ_[p] ℚ_[p]), valuation_eq_one_iff_notMem]
    simpa only [IsDiscreteValuationRing.maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd] using hz
  have hm : (C • W).IsMinimal ℤ_[p] := by
    refine ⟨⟨by simpa only [one_smul] using hi, ?_⟩⟩
    intro D _ _
    simp only [one_smul]
    change (valuation_Δ_aux ℤ_[p] (D • (C • W))).val ≤ (valuation_Δ_aux ℤ_[p] (C • W)).val
    rw [valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (C • W), hv]
    exact (valuation_Δ_aux ℤ_[p] (D • (C • W))).property
  have hn : W.Δ ≠ 0 := by
    intro he
    rw [variableChange_Δ, he, mul_zero, map_zero] at hv
    exact zero_ne_one hv
  exact ((exponent_spec p h W hn).1.2 C hm).1 ((hasGoodReduction_iff _ _).mpr ⟨hm, hv⟩)

example (h : ArithmeticInput 2) : exponent 2 h (ShortModel.padicCurve 2 ⟨0, 16⟩) = 0 := by
  let C : VariableChange ℚ_[2] := ⟨Units.mk0 2 (by norm_num), 0, 0, 4⟩
  have he : C • ShortModel.padicCurve 2 ⟨0, 16⟩ =
      (⟨0, 0, 1, 0, 0⟩ : WeierstrassCurve ℤ_[2]).baseChange ℚ_[2] := by
    ext <;> norm_num [variableChange_def, C, ShortModel.padicCurve, baseChange,
      Units.val_inv_eq_inv_val]
  refine test_good_change h _ C (-27) (by decide) ⟨⟨_, he⟩⟩ ?_
  rw [he]
  norm_num [baseChange, map_Δ, Δ, b₂, b₄, b₆, b₈]

example (h : ArithmeticInput 3) : exponent 3 h (ShortModel.padicCurve 3 ⟨-27, 783⟩) = 0 := by
  let C : VariableChange ℚ_[3] := ⟨Units.mk0 3 (by norm_num), 3, 0, 0⟩
  have he : C • ShortModel.padicCurve 3 ⟨-27, 783⟩ =
      (⟨0, 1, 0, 0, 1⟩ : WeierstrassCurve ℤ_[3]).baseChange ℚ_[3] := by
    ext <;> norm_num [variableChange_def, C, ShortModel.padicCurve, baseChange,
      Units.val_inv_eq_inv_val]
  refine test_good_change h _ C (-496) (by decide) ⟨⟨_, he⟩⟩ ?_
  rw [he]
  norm_num [baseChange, map_Δ, Δ, b₂, b₄, b₆, b₈]

end
