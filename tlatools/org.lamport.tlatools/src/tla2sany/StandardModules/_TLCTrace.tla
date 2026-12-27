---------------------------- MODULE _TLCTrace ----------------------------
LOCAL INSTANCE TLC
LOCAL INSTANCE TLCExt
LOCAL INSTANCE Sequences
LOCAL INSTANCE Naturals

\* This operator has a Java module override (tlc2.module._TLCTrace#ioDeserialize).
LOCAL _TLCTraceDeserialize(absoluteFilename) ==
    TRUE

\* This operator has a Java module override (tlc2.module._TLCTrace#ioSerialize).
LOCAL _TLCTraceSerialize(val, absoluteFilename) ==
    TRUE

----------------------------------------------------------------------------
\* Serialize a trace to a file.

CONSTANT _TLCTraceFile

LOCAL _TLCTrace0(verbose) ==
    IF CounterExample.state = {} \/ ("console" \in DOMAIN CounterExample /\ CounterExample["console"] = FALSE) THEN TRUE ELSE
        /\ LET trace == ToTrace(CounterExample)
               vars  == UNION { DOMAIN trace[i] : i \in DOMAIN trace }
           IN _TLCTraceSerialize([counterexample |-> CounterExample, vars |-> vars], _TLCTraceFile)
        /\ IF verbose THEN PrintT("CounterExample written: " \o _TLCTraceFile) ELSE TRUE

LOCAL _TLCTraceSilent ==
    _TLCTrace0(FALSE)

_TLCTrace ==
    _TLCTrace0(TRUE)

----------------------------------------------------------------------------
\* Deserialize a trace created by _TLCTrace above.

CONSTANT _TLCTraceInputFile   \* Used by -loadTrace tlc

LOCAL _TLCTraceFileDeserialized ==
    _TLCTraceDeserialize(_TLCTraceInputFile)

\* This operator has a Java module override (tlc2.module._TLCTrace#tlcState).
LOCAL _TLCState ==
	TRUE

\* A liveness counterexample's action graph contains a closing edge that
\* completes the lasso. In a forward path s1->s2->...->sn every edge
\* satisfies target[1] > source[1]; the closing edge is the unique edge
\* where target[1] <= source[1] (back-to-state: <, stuttering: =).
LOCAL _TLCTraceLassoTarget ==
    LET actions == _TLCTraceFileDeserialized["counterexample"]["action"]
    IN IF \E e \in actions : e[3][1] <= e[1][1]
       THEN (CHOOSE e \in actions : e[3][1] <= e[1][1])[3][1]
       ELSE 0

\* Match and fingerprint the successor of the last recorded state at the
\* lasso target. Otherwise every successor satisfies the constraint and
\* replay can explore unrelated cycles. For safety traces the target is 0,
\* which matches no pair and leaves the constraint vacuously true.
LOCAL _TLCTraceReplayLevel ==
    LET level == TLCGet("level")
        trace == _TLCTraceFileDeserialized["counterexample"]["state"]
    IN IF \E pair \in trace : pair[1] = level
       THEN level
       ELSE _TLCTraceLassoTarget

LOCAL _TLCTraceConstraint ==
    LET level == _TLCTraceReplayLevel
        dump  == _TLCTraceFileDeserialized
        trace == dump["counterexample"]["state"]
        vars  == dump["vars"]
    IN \A pair \in trace:
            pair[1] = level =>
                \* When loading a trace with a subset of variables, only check the
                \* variables that exist in both the trace and the current state.
                \* This allows trace replay with specs that have different variable
                \* sets than the original spec that produced the trace. Another
                \* scenario is when the spec uses ALIAS to rename, add, or remove
                \* variables.
                \A v \in vars \cap DOMAIN _TLCState:
                        _TLCState[v] = pair[2][v]

\* VIEW for trace replay. Includes TLCGet("level") to prevent premature
\* state collapsing within the trace. For liveness traces, the level
\* beyond the trace is mapped to the lasso target so the cycle can close.
LOCAL _TLCTraceView ==
    << _TLCTraceReplayLevel, _TLCState >>

=============================================================================
