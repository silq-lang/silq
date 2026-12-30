// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0

import options,util;

enum commit = tryImport!(".git/"~tryImport!(".git/HEAD","ref: ")["ref: ".length..$],"unknown commit");

// TODO: auto-format depending on size of console
enum help=`Silq type checker and simulator
Usage: silq [OPTION]... [FILE]...

The options below may be used.
--run                run main function in simulator
--run-on=exp         run main function on argument given by exp
--run-on-each=exp    run main function on each element of exp
--run=exp            run expression exp
--repeat=n           repeat the run n times
--trace              print statements as they run together with the program state
--seed=n             use a fixed random seed for repeatable experiments
--project-forget     if a forget statement fails for some basis states, drop them and go on

--fmt=MODE           quantum state formatting: MODE = STYLE-COORDS
--style=STYLE        verbosity: compact | verbose (overrides --fmt style)
--coords=COORDS      amplitudes: cartesian | polar (overrides --fmt coords)
--top[=k]            sort by amplitudes [restrict to top-k]
--print-format=FMT   output of a run: pretty | json-stream (one JSON line per event)

--inference-limit=n  use at most n iterations for inferring fixed points

--arithmetic-default implement arithmetic operators with the original circuits (default)
--arithmetic-mbu     implement arithmetic operators with measurement-based uncomputation
--arithmetic-no-mbu  as --arithmetic-mbu, but uncompute automatically or manually instead

--summarize=...      summarize function declarations and exit (ex: --summarize=[name,arg-arity,ret-arity])
--error-json         print diagnostics in json format
--lsp                run as a language server (JSON-RPC over stdin/stdout)

--help               display this help and exit

Recognized file extensions: *.slq

Build: `~__DATE__~` `~__TIME__~`
Commit: `~commit~`
`;

// TODO: replace this by something more digestible?
enum syntax="input language syntax (example)
see 'test' directory for more examples

"~tryImport!("test/synopsis.slq","example not available for this build.")["// skipped\n\n".length..$];

